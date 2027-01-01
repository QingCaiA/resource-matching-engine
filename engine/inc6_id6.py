"""Transactional incremental backend for the DEFAULT5 identity branch.

Use a scratch state = committed.copy(), call produce on state, then publish
state only after the normal DEFAULT5 check *and* service checks succeed.
No changes to identity_default5.check or to the proof language.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product, combinations
from time import perf_counter_ns as now
from copy import deepcopy
from inc6_identity_default5.syntax import need, blob
from inc6_identity_default5.wire import assign, Undecided
from inc6_identity_default5.model import network, digest
from inc6_identity_default5.flow import optimize, prove
from inc6_identity_default5.policy import weights, strategy
from inc6_identity_default5.solve import domains, profiles, patterns, ledger_min, witness_prices


def bits(state):
    """Exact compact JSON length of the in-memory cache's structural data."""
    return 8 * len(blob(state))


def _count(C, old, fresh, trace):
    # Compile numeric transition operators afresh. Their equality is sufficient:
    # mixed-radix digits do not need to retain their former business labels.
    sig = defaultdict(int)
    for row in C.rows:
        atoms = {}
        for a in row:
            j, g, _, e, w = C.info[a['id']]
            n, v = atoms.get((j, g, e), (0, 0))
            atoms[j, g, e] = n + 1, v + w
        sig[tuple(sorted(atoms.items()))] += 1
    menus = defaultdict(list)
    rad = 1
    for T, k in sig.items():
        for (j, g, e), (n, v) in T:
            menus[j].append((rad, k, g, e, n, v))
        rad *= k + 1
    C.M.c['request_types'] = len(sig)
    types = defaultdict(list)
    for t in C.P.values():
        types[tuple(sorted(C.d['eligible'][t]))].append(t)
    changes, scale, bases = {}, 1, []
    for group in types.values():
        bases.append((group, scale))
        for t in group:
            changes[t] = scale
        scale *= 1 + len(group)
    prior = old.get('sweep', ())
    tape = fresh['sweep'] = []
    D = ((0, 0, 0, 0, 1, 1),)
    for pos, j in enumerate(sorted(C.people, key=lambda j: len(menus[j]))):
        inc = changes.get(C.P.get(j), 0)
        op = inc, tuple(menus[j])
        if pos < len(prior) and prior[pos][0] == op and (not pos or D == prior[pos - 1][1]):
            _, D, steps = prior[pos]
            trace['reused_layers'] += 1
            trace['saved_states'] += len(D)
            trace['saved_transitions'] += steps
        else:
            nxt = {(x, g, e, h): (n, w) for x, g, e, h, n, w in D}
            steps = 0
            for x, g, e, h, n, w in D:
                for step, size, f, u, t, z in menus[j]:
                    copies = size - x // step % (size + 1)
                    if copies:
                        key = x + step, g | f, e | u, h + inc
                        a, b = nxt.get(key, (0, 0))
                        nxt[key] = a + n * copies * t, b + w * copies * z
                        steps += 1
            D = tuple((*key, n, w) for key, (n, w) in nxt.items())
            trace['built_layers'] += 1
            trace['actual_states'] += len(D)
            trace['actual_transitions'] += steps
        # Keep the cold budgets even when hot work is cheaper.
        C.M.charge('states', len(D))
        C.M.charge('transitions', steps)
        tape.append((op, D, steps))

    # Decode with today's radices, admissibility and denominators. A change
    # confined to a pool outside the active neighbourhood has no effect.
    saved = dict(old.get('hall', ()))
    current, allowed, masses, total = {}, {}, [0] * 4, 0
    for x, g, e, h, n, w in D:
        if x != rad - 1:
            continue
        if (e, h) not in allowed:
            jobs = C.jobs(e)
            for group, stride in bases:
                jobs.extend(group[:h // stride % (len(group) + 1)])
            N = tuple(sorted(tuple(sorted(C.d['eligible'][t])) for t in jobs))
            caps = tuple((p, min(len(jobs), C.d['pools'][p])) for p in sorted({p for J in N for p in J}))
            address = N, caps
            if address not in current:
                if address in saved:
                    current[address] = saved[address]
                    trace['reused_hall'] += 1
                else:
                    current[address] = assign(C.d, jobs) is not None
                    trace['built_hall'] += 1
            allowed[e, h] = current[address]
        if allowed[e, h]:
            masses[g] += w
            total += n
    fresh['hall'] = tuple(current.items())
    return total, [Q(v, C.weight ** len(C.rows)) for v in masses]


def _unique(net, flow, p):
    """Can any other optimal integral flow exist? Assumes feasible optimum.

    Contract bidirectional zero-slack edges after detecting an undirected
    cycle. The remaining directed zero graph must be acyclic, loops included.
    DEFAULT5's network has no self-arcs or parallel copies with same endpoints.
    """
    t, _, edges = net
    parent = list(range(t + 1))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    one_way = []
    for x, (u, v, b, w) in zip(flow, edges):
        if b == 0 or w + p[u] - p[v]:
            continue
        if 0 < x < b:
            a, c = find(u), find(v)
            if a == c:
                return False
            parent[a] = c
        else:
            one_way.append((u, v) if x == 0 else (v, u))
    adj = defaultdict(list)
    deg = [0] * (t + 1)
    for u, v in one_way:
        a, c = find(u), find(v)
        adj[a].append(c)
        deg[c] += 1
    queue = [i for i, d in enumerate(deg) if not d]
    for u in queue:
        for v in adj.get(u, ()):
            deg[v] -= 1
            if not deg[v]:
                queue.append(v)
    return len(queue) == t + 1


def _rebind(old_net, proof, net, trace):
    t, k, E = net
    if old_net[:2] != net[:2]:
        return
    old = old_net[2]
    if 'cut' in proof:
        # Same capacities => the inclusion-minimal minimum source shore
        # reachable in the residual graph is invariant under repricing.
        if len(old) == len(E) and all(x[:3] == y[:3] for x, y in zip(old, E)):
            trace['repriced_cuts'] += 1
            return proof
        return
    # Endpoints, not old positions, carry tentative positive flows.
    values = {old[i][:2]: x for i, x in proof['flow']}
    f = [values.pop(edge[:2], 0) for edge in E]
    if values or any(x > edge[2] for x, edge in zip(f, E)):
        return
    # All positive flows have been mapped one-to-one with unchanged endpoints.
    # This preserves conservation. Residual shortest paths give the canonical
    # current potentials or detect a negative cycle and force fallback.
    try:
        cert = prove(net, f, None)
    except ArithmeticError:
        trace['negative_cycles'] += 1
        return
    if not _unique(net, f, cert['potential']):
        trace['tie_fallbacks'] += 1
        return
    trace['rebound_flows'] += 1
    return cert


class _Bank:
    def __init__(self, C, ns, old, fresh, trace):
        self.C, self.ns, self.trace = C, ns, trace
        self.records, self.cache, self.edges = {}, {}, 0
        self.prev = dict(old.get('nets', ()))
        self.curr = {}
        self.ordinal = old.get('nets', ())
        self.tape = fresh['nets'] = []

    def get(self, slots, e):
        C = self.C
        start = now()
        key = e, tuple(tuple(sorted(S.items())) for S in slots)
        if key in self.cache:
            self.ns['cache'] += now() - start
            C.M.c['hits'] += 1
            return self.cache[key]
        C.M.charge('networks')
        t, k, edges = network(C, slots, e)
        net = t, k, tuple(edges)
        self.edges += len(edges)
        p = self.curr.get(net)
        if p is not None:
            self.trace['within_step'] += 1
        else:
            p = self.prev.get(net)
            if p is not None:
                self.trace['exact_networks'] += 1
        self.ns['cache'] += now() - start
        if p is None and len(self.tape) < len(self.ordinal):
            start = now()
            # An ordinal is a hint only. Recheck on the complete new network.
            prior, trial = self.ordinal[len(self.tape)]
            self.trace['rebind_attempts'] += 1
            p = _rebind(prior, trial, net, self.trace)
            self.ns['rebind'] += now() - start
        if p is None:
            start = now()
            f, cut = optimize(net)
            self.trace['optimized'] += 1
            self.trace['optimized_edges'] += len(edges)
            self.ns['flow'] += now() - start
            start = now()
            p = prove(net, f, cut)
            self.ns['certificate'] += now() - start
        start = now()
        self.curr[net] = p
        self.tape.append((net, p))
        self.records[digest(net)] = deepcopy(p)
        self.ns['certificate'] += now() - start
        start = now()
        out = None
        if 'flow' in p:
            assignment = {}
            total = 0
            for i, x in p['flow']:
                u, v, _, w = edges[i]
                total += x * w
                if 1 <= u <= len(slots):
                    assignment[u] = C.people[v - k - 1]
            out = total, [assignment[i + 1] for i in range(len(slots))]
        self.cache[key] = out
        self.ns['cache'] += now() - start
        return out


def _policies(d, old, fresh, trace):
    scope = blob([d['bans'], d['rule']]).decode()
    fresh['game'] = scope
    prev = dict(old.get('policies', ())) if old.get('game') == scope else {}
    seen = {}
    fresh['policies'] = []

    def lookup(d, S, costs, stats):
        key = S, tuple(str(costs[g]) for g in S)
        cached = seen.get(key)
        if cached is None:
            cached = prev.get(key)
            if cached is not None:
                trace['reused_games'] += 1
        if cached is not None:
            value, beliefs = cached
            stats['beliefs'] += beliefs
            trace['saved_beliefs'] += beliefs
            if stats['beliefs'] > 100000:
                raise Undecided('controller search budget')
            pol = (Q(value[0]), value[1]) if value else None
        else:
            before = stats['beliefs']
            pol = strategy(d, S, costs, stats)
            beliefs = stats['beliefs'] - before
            trace['actual_beliefs'] += beliefs
            trace['built_games'] += 1
            cached = ((str(pol[0]), pol[1]) if pol else None), beliefs
        if key not in seen:
            seen[key] = cached
            fresh['policies'].append((key, cached))
        return pol
    return lookup


# DEFAULT5 support enumeration and restoration, with local caches injected.
def produce(C,source,ns,state):
    d=C.d
    fresh={}
    trace=Counter({k:0 for k in (
        'reused_layers','built_layers','saved_states','actual_states','saved_transitions','actual_transitions',
        'reused_hall','built_hall','exact_networks','within_step','optimized','optimized_edges',
        'rebind_attempts','rebound_flows','repriced_cuts','negative_cycles','tie_fallbacks',
        'reused_games','built_games','saved_beliefs','actual_beliefs')})
    tick=now()
    bank=_Bank(C,ns,state,fresh,trace)
    strategy=_policies(d,state,fresh,trace)
    ns['cache']+=now()-tick
    tick=now(); n,m=_count(C,state,fresh,trace)
    ns['ledger_count']=now()-tick
    tick=now(); before=sum(ns.values())
    low=ledger_min(C,bank)
    ledger=[]
    for i,bit in enumerate((0,1,2)):
        mass=sum((m[g] for g in range(4) if not g&bit),Q(0))
        need((low[i] is None)==(mass==0),'mass/price mismatch')
        ledger.append(dict(y=[],ban=([None]+d['bans'])[i],mass=str(mass),
                           cost=None if low[i] is None else str(Q(low[i],C.cost))))
    ns['ledger_build']=now()-tick-(sum(ns.values())-before)
    a=dict(n=n,audit=ledger,plan=None,archive=[])
    stats=dict(beliefs=0)
    tick=now();before=sum(ns.values())
    supports={}
    if n:
        for h in range(1,min(4,d['H'])+1):
            for S in combinations(range(4),h):
                W=weights(S,m)
                if W: supports[S]=W
    best=None
    if supports:
        for e in C.paid:
            price,q=domains(C,e)
            locked=[{j:x for j,(x,a0) in price[i].items()} for i in C.K]
            menu=profiles(C,q)
            for S,W in supports.items():
                for T in product(*(menu[g] for g in S)):
                    C.M.charge('branches')
                    if C.lex:
                        for code,chosen,costs in witness_prices(C,e,S,T,q,locked,low,bank):
                            begin=now();pol=strategy(d,S,costs,stats);ns['strategy']+=now()-begin
                            if pol and (d.get('B') is None or pol[0]<=Q(d['B'])):
                                if best is None or (len(S),pol[0])<best:
                                    best=len(S),pol[0]
                                    witness=S,W,T,code,chosen,price,q,costs,pol
                        continue
                    extras=[sum(x for _,x in row) for row in T]
                    # The empty-ban column pins down the only possible common cost.
                    required=low[0]-min(extras)
                    if any(min((x+required for x,g in zip(extras,S) if not g&b),default=None)!=L
                           for b,L in zip((1,2),low[1:])): continue
                    costs={g:Q(x+required,C.cost) for g,x in zip(S,extras)}
                    evaluated=False
                    for blocks,code in patterns(C,S,T,q):
                        z=bank.get(locked+blocks,e)
                        if z is None or z[0]!=required or evaluated: continue
                        evaluated=True
                        begin=now()
                        pol=strategy(d,S,costs,stats)
                        ns['strategy']+=now()-begin
                        if pol and (d.get('B') is None or pol[0]<=Q(d['B'])):
                            if best is None or (len(S),pol[0])<best:
                                best=len(S),pol[0]
                                witness=S,W,T,code,z[1],price,q,costs,pol
                        # Every realization of this quote has the same continuation game.
    ns['profiles']=now()-tick-(sum(ns.values())-before)
    tick=now()
    if best:
        S,W,T,code,chosen,price,q,costs,(v,policy)=witness
        rows=[]; jobs=set()
        for r,g in enumerate(S):
            A=[None]*len(C.rows)
            for i,j in zip(C.K,chosen): A[i]=price[i][j][1]
            for b,i in enumerate(C.V): A[i]=q[i][T[r][b]][chosen[len(C.K)+code[r][b]]]
            a['archive'].append([[x['id']] for x in A])
            task=sorted({t for x in A for t in x.get('tasks',[])})
            jobs.update(task)
            rows.append(dict(fail=sorted({b for x in A for b in x.get('fail',[])}),
                             cool=[],x=str(W[g]),cost=str(costs[g]),tasks=task))
        dep=assign(d,jobs);need(dep is not None,'deployment')
        a['plan']=dict(bans=d['bans'],rows=rows,policy=deepcopy(policy),value=str(v),assignment=dep)
    ns['restore']=now()-tick
    tick=now()
    certificate=dict(format='identity-flow/1',source=digest(source),shape=C.L,networks=bank.records)
    ns['certificate']+=now()-tick
    stats.update(edges=bank.edges,supports=len(supports),**C.M.c)
    stats['incremental']=dict(trace)
    state.update(fresh)
    return a,certificate,stats

