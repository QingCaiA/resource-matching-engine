"""Verified preflight for MEMORY5 on compiled path problems. No table search.

Only the *demand coordinates* are permuted, never the physical table rows.
An optional channel is erased if no two of its occurrences can coexist.
The reverse certificate check uses graph reachability, not the planner.
"""
from collections import defaultdict
from core5.uc_contract import need, fields

_SCAN = 1_200_000


def _materialize(d, cert):
    order = cert['order']
    inv = {j:i for i,j in enumerate(order)}
    erase = set(cert['erase'])
    a = [dict(e, channel=None) if e.get('channel') in erase else e for e in d['arcs']]
    u = dict(d, arcs=a, demands=[d['demands'][i] for i in order])
    if 'limits' in d:
        u['limits'] = [[[inv[i] for i in S],b] for S,b in d['limits']]
    def index(t):
        return inv[t] if type(t) is int else [index(x) for x in t]
    if d.get('tree') is not None:
        u['tree'] = index(d['tree'])
    return u


def _cap(d):
    return _SCAN // (3*len(d['arcs'])+len(d['demands'])+1)


def plan(d):
    """Return (reduced input, tiny certificate, deterministic work report)."""
    edges = d['arcs']
    D = d['demands']
    adj = defaultdict(list)
    places = defaultdict(list)
    for e in edges:
        adj[e['src']].append(e)
        if e.get('channel') is not None:
            places[e['channel']].append(e)
    # Mark unique source or many sources. Each vertex can change twice.
    own = {}
    todo = []
    def put(v, i):
        if v not in own:
            own[v] = i
        elif own[v] != -1 and own[v] != i:
            own[v] = -1
        else:
            return
        todo.append(v)
    for i,(s,t) in enumerate(D):
        put(s,i)
    scans = 0
    while todo:
        v = todo.pop()
        for e in adj[v]:
            scans += 1
            put(e['dst'], own[v])
    erase = set()
    candidates = sorted(places.keys()-set(d.get('must',())))
    for c in candidates[:_cap(d)]:
        occ = places[c]
        sources = {own[e['src']] for e in occ if e['src'] in own}
        if len(sources)>1 or -1 in sources:
            continue
        # No walk from an occurrence head to any occurrence tail.
        tails = {e['src'] for e in occ}
        hit = {e['dst'] for e in occ}
        queue = list(hit)
        while queue:
            v = queue.pop()
            if v in tails:
                break
            for e in adj[v]:
                scans += 1
                w = e['dst']
                if w not in hit:
                    hit.add(w)
                    queue.append(w)
        else:
            erase.add(c)
    # Put the largest private signal alphabet at the symmetry-breaking leaf.
    # This is a heuristic for local work, never an infeasibility test.
    signals = [set() for _ in D]
    for e in edges:
        i = own.get(e['src'],-1)
        if i>=0:
            c = e.get('channel')
            if c is not None and c not in erase:
                signals[i].add(('channel',c))
            for k in ('fail','cool','tasks'):
                signals[i].update((k,v) for v in e.get(k,()))
    scores = list(map(len,signals))
    first = max(range(len(D)),key=scores.__getitem__)
    order = list(range(len(D)))
    order[0],order[first] = order[first],order[0]
    cert = dict(format='CUT6/1',order=order,erase=sorted(erase))
    stats = dict(erased=len(erase),channels=len(places),first=first,
                 source_score=scores[0],best_score=scores[first],
                 scans=scans,considered=min(_cap(d),len(candidates)),
                 edges=len(edges),demands=len(D))
    return _materialize(d,cert),cert,stats


def check_plan(d,cert):
    """Cold graph proof, independent of forward ownership propagation and scoring."""
    fields(cert,'format order erase')
    order,drop = cert['order'],cert['erase']
    need(cert['format']=='CUT6/1','memory transformation format')
    need(type(order) is list and all(type(i) is int for i in order)
         and sorted(order)==list(range(len(d['demands']))),'demand permutation')
    need(type(drop) is list and len(drop)<=_cap(d) and all(type(c) is str for c in drop)
         and sorted(set(drop))==drop and not set(drop).intersection(d.get('must',())),
         'mandatory or invalid channel erasure')
    pred = defaultdict(set)
    tails = defaultdict(set)
    heads = defaultdict(set)
    for e in d['arcs']:
        x,y,c = e['src'],e['dst'],e.get('channel')
        pred[y].add(x)
        tails[c].add(x)
        heads[c].add(y)
    for c in drop:
        need(tails[c],'missing channel')
        reached = set(tails[c])
        queue = list(reached)
        for y in queue:
            for x in pred[y]:
                if x not in reached:
                    reached.add(x)
                    queue.append(x)
        need(heads[c].isdisjoint(reached),'possible repeated channel in one route')
        need(sum(s in reached for s,t in d['demands'])<=1,
             'possible repeated channel across demands')
    return _materialize(d,cert)


def permute(a,cert,back=False):
    """Move compiled archive coordinates. The audit object stays in reduced form."""
    order = cert['order']
    if back:
        order = sorted(range(len(order)),key=order.__getitem__)
    rows = a['archive']
    need(type(rows) is list and all(type(r) is list and len(r)==len(order) for r in rows),
         'archive dimensions')
    return dict(a,archive=[[r[i] for i in order] for r in rows])
