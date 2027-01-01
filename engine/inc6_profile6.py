"""Incremental single-pivot backend. Shares exact strategy keys with id6."""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod
from time import perf_counter_ns as tick
from inc6_id6 import _policies, bits
from inc6_profile5.solver import partitions, weights
from inc6_profile5.assignment import hungarian
from inc6_profile5.wire import group, fits, assign, Limit
from inc6_profile5.syntax import need, num, blob


def _ledger(by, pi, people, bans, dep, stats, old, fresh, trace):
    # A leave-one-channel-out count for every possible pivot channel.
    r, n = len(by)-1, len(people)
    scale = [lcm(*(num(a['weight']).denominator for a in row)) for row in by]
    C, pivot = defaultdict(list), defaultdict(list)
    i = 0
    for j, row in enumerate(by):
        for a in row:
            w = int(scale[j] * num(a['weight']))
            if j != pi:
                C[a['channel']].append((1 << i, w))
            else:
                g = group(a, bans)
                if fits(dep, r + 1, {(g, str(num(a['cost'])))}):
                    pivot[a['channel']].append((g, w))
        if j != pi:
            i += 1
    key = r, tuple(tuple(C[s]) for s in people)
    stats.update(ledger_states=0, extensions=0)

    def step(D, s, j):
        threshold = r + j - n
        nxt = {m: v for m, v in D.items() if m.bit_count() >= threshold}
        cnt = 0
        for m, (v, w) in D.items():
            if m.bit_count() < threshold - 1:
                continue
            for b, x in C[s]:
                if m & b:
                    continue
                cnt += 1
                a, z = nxt.get(m | b, (0, 0))
                nxt[m | b] = a + v, z + x * w
        stats['extensions'] += cnt
        stats['ledger_states'] += len(nxt)
        return nxt

    if key == old.get('common_key'):
        marginal, states, extensions = old['common_scan']
        stats.update(ledger_states=states, extensions=extensions)
        trace.update(saved_states=states, saved_transitions=extensions, reused_marginals=n)
    else:
        pre = [{0: (1, 1)}]
        for j, s in enumerate(people):
            pre.append(step(pre[-1], s, j+1))
        tail = pre[0]
        marginal = [None] * n
        for j in reversed(range(n)):
            a = z = 0
            for m, (cnt, w) in pre[j].items():
                t = tail.get(((1 << r) - 1) ^ m)
                if t:
                    a += cnt * t[0]
                    z += w * t[1]
            marginal[j] = a, z
            tail = step(tail, people[j], n-j)
        states, extensions = stats['ledger_states'], stats['extensions']
        trace.update(actual_states=states, actual_transitions=extensions, built_marginals=n)
    fresh['common_key'] = key
    fresh['common_scan'] = marginal, states, extensions
    total, mass = 0, [0] * 4
    for s, (a, z) in zip(people, marginal):
        for g, x in pivot[s]:
            total += a
            mass[g] += z * x
    return total, [Q(w, prod(scale)) for w in mass]


def _normal(C):
    # Hungarian's deterministic row-insertion trace is covariant under
    # a positive common scale and an arbitrary shift of each row.
    shifts = tuple(row[0] for row in C)
    diff = tuple(tuple(x-u for x in row) for row, u in zip(C, shifts))
    scale = gcd(*(x for row in diff for x in row)) or 1
    if scale != 1:
        diff = tuple(tuple(x//scale for x in row) for row in diff)
    return diff, scale, shifts


def _assignments(old, fresh, trace):
    previous, current = dict(old.get('hungarian', ())), {}
    fresh['hungarian'] = []

    def dual(C):
        N, k, b = _normal(C)
        if N in current:
            trace['within_step'] += 1
            z, _, _ = current[N]
        elif N in previous:
            z, old_k, old_b = previous[N]
            trace['exact_matrices' if (k, b) == (old_k, old_b) else 'affine_matrices'] += 1
        else:
            z = hungarian(N)
            trace['optimized'] += 1
        if N not in current:
            current[N] = z, k, b
            fresh['hungarian'].append((N, current[N]))
        return dict(perm=list(z['perm']), left=[k*x+y for x,y in zip(z['left'], b)],
                    right=[k*x for x in z['right']])
    return dual


# DEFAULT5 price enumeration and restoration, with local caches injected.
def charge_tables(by,pi,people,offers,dep,stats,hungarian):
    # Distinct slots may denote the same pilot channel precisely within a block.
    rows=[row for i,row in enumerate(by) if i!=pi]; r=len(rows)
    unit=lcm(*(num(a['cost']).denominator for row in rows for a in row))
    ref=[]
    for row in rows:
        edges={}
        for a in row:
            j=a['channel']
            if j not in edges or num(a['cost'])<num(edges[j]['cost']): edges[j]=a
        ref.append(edges)
    f=lambda a:int(unit*num(a['cost']))
    R=sum(max((abs(f(a)) for a in row.values()),default=0) for row in ref)
    M=2*R+1
    common=[[f(row[j]) if j in row else M for j in people] for row in ref]
    options=[[None]+sorted(c for g,c in offers if g==i) for i in range(4)]
    stats.update(partitions=0,duals=0)
    bounds={}; feasible=[]
    for price in product(*options):
        S=tuple(i for i,c in enumerate(price) if c is not None)
        if not S: continue
        for blocks in partitions(S):
            stats['partitions']+=1
            dom=[set.intersection(*(set(offers[g,price[g]]) for g in b)) for b in blocks]
            if not all(dom) or len(people)<r+len(blocks): continue
            if not fits(dep,r+len(blocks),{(i,price[i]) for i in S}): continue
            C=common+[[0 if j in block else M for j in people] for block in dom]
            key=blob([price,blocks]).decode()
            proof=hungarian(C); bounds[key]=proof
            stats['duals']+=1
            if stats['duals']>10000: raise Limit('assignment certificate budget')
            pi_cols=proof['perm']; cost=sum(u[j] for u,j in zip(C,pi_cols))
            if cost>R: continue
            selected=[row[people[j]] for row,j in zip(ref,pi_cols)]
            pilots={g:offers[g,price[g]][people[j]][0] for b,j in zip(blocks,pi_cols[r:]) for g in b}
            feasible.append((S,{i:Q(price[i])+Q(cost,unit) for i in S},selected,pilots))
    return bounds,feasible

def produce(comp,ns,state):
    d,p,by,people,dep,offers,plan=comp
    stats=dict(beliefs=0)
    t=tick()
    fresh={}
    trace=Counter({k:0 for k in (
        'reused_marginals','built_marginals','saved_states','actual_states','saved_transitions',
        'actual_transitions','exact_matrices','affine_matrices','within_step','optimized',
        'reused_games','built_games','saved_beliefs','actual_beliefs')})
    strategy=_policies(d,state,fresh,trace)
    dual=_assignments(state,fresh,trace)
    ns['profile_cache']=tick()-t
    t=tick(); n,w=_ledger(by,p,people,d['bans'],dep,stats,state,fresh,trace)
    ns['ledger']=tick()-t;t=tick()
    bounds,L=charge_tables(by,p,people,offers,dep,stats,dual)
    ns['matching_proof']=tick()-t;t=tick()
    audit=[]; targets=[]
    for bit,ban in zip((0,1,2),[None]+d['bans']):
        low=min((c[S[0]] for S,c,_,_ in L if len(S)==1 and not S[0]&bit),default=None)
        mass=sum(x for i,x in enumerate(w) if not i&bit)
        need((mass==0)==(low is None),'original feasibility')
        targets.append(low)
        audit.append(dict(y=[],ban=ban,mass=str(mass),cost=None if low is None else str(low)))
    best=None
    for S,c,common,pilots in L:
        if len(S)>plan['effective_H'] or (best and len(S)>best[0]): continue
        W=weights(S,w)
        if not W: continue
        if any(min((c[g] for g in S if not g&f),default=None)!=t for f,t in zip((0,1,2),targets)): continue
        z=strategy(d,S,c,stats)
        if not z or (d.get('B') is not None and z[0]>num(d['B'])): continue
        if best and best<=(len(S),z[0]): continue
        best=(len(S),z[0]); chosen=S,c,W,common,pilots,z
    ns['search']=tick()-t;t=tick()
    a=dict(n=n,audit=audit,plan=None,archive=[])
    if best:
        S,c,W,common,pilots,(v,policy)=chosen
        rows=[]; alljobs=set()
        for g in S:
            es=common[:p]+[pilots[g]]+common[p:]
            a['archive'].append([[u['id']] for u in es])
            tasks=set().union(*(u.get('tasks',[]) for u in es)); alljobs|=tasks
            rows.append(dict(cost=str(c[g]),x=str(W[g]),fail=sorted(pilots[g].get('fail',[])),cool=[],tasks=sorted(tasks)))
        actual=assign(d,alljobs)
        need(actual is not None,'joint deployment')
        a['plan']=dict(bans=d['bans'],assignment=actual,rows=rows,value=str(v),policy=deepcopy(policy))
    ns['restore']=tick()-t
    stats['incremental']=dict(trace)
    state.update(fresh)
    return a,dict(format='pivot-profile/2',pivot=p,deployment=dep,bounds=bounds),stats
