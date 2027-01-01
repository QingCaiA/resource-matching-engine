"""One-generation incremental compiler for DEFAULT5 binary nodes.

The session supplies private, disjoint old and fresh dictionaries. Cached
objects are immutable snapshots. No cached witness, price optimization,
policy, proof or audit verdict is ever returned. Checkers need no cache.
"""
from time import perf_counter_ns as tick
from types import SimpleNamespace
from core5.uc_contract import need


def _counter():
    return dict(hits=[], rebuilt=[], lookup_ns=0, store_ns=0,
                arguments=0, entries=0, skipped=0)


def ledger(P, hot):
    """Build the raw mass/price ledger, sharing only exact node responses."""
    old, fresh, report = hot
    need(old is not fresh, 'separate cache generations')
    start = tick()
    d = P.d
    seat = (tuple(sorted(d['pools'].items())),
            tuple(sorted((x,tuple(p)) for x,p in d['eligible'].items())))
    # A changed eligibility system can alter a closed component without
    # changing its port labels. Invalidate both levels conservatively.
    fresh['seat'] = seat
    report['same_seats'] = old.get('seat') == seat
    prev = old if report['same_seats'] else {}
    report['ledger'] = cnt = _counter()
    report['gates'] = _counter()
    cnt['lookup_ns'] = tick() - start
    for v in P.nodes:
        t = tick()
        if v.i is not None:
            args = (tuple(P.L[v.i].items()),)
            states = 0
        else:
            args = (v.A._hot_stats,v.B._hot_stats)
            states = len(args[0])*len(args[1])
        cnt['arguments'] += sum(map(len,args))
        key = ('stats-1',v.i,v.U,v.E,v.must,args)
        packed = prev.get(key)
        if packed is not None:
            cnt['hits'].append(v.pos)
            cnt['skipped'] += states
            v.stats = dict(packed)
        cnt['lookup_ns'] += tick()-t
        if packed is None:
            cnt['rebuilt'].append(v.pos)
            v.count()
        t = tick()
        if packed is None:
            packed = tuple(v.stats.items())
        v._hot_stats = fresh[key] = packed
        cnt['entries'] += len(packed)
        cnt['store_ns'] += tick()-t
    # Invoke the original column loop unchanged on a view with no outstanding
    # nodes. Recalculate every history column, with the NEW bans and limits.
    view = SimpleNamespace(nodes=(),d=d,root=P.root,meter=P.meter)
    type(P).ledger(view)
    P.n,P.audit = view.n,view.audit


def _interface(v):
    # Child gate IDs refer to the current P.gates. Join topology only sees
    # these IDs and public table annotations, never hidden child terms/prices.
    return tuple((A,E,tuple(R.items()),u) for A,E,R,u in v.table)


def load_gate(P,v,hot):
    """Call once before the node's bucket loop. A hit replaces the loop."""
    t = tick()
    old, fresh, report = hot
    cnt = report['gates']
    caps = tuple((j,P.scopes[2][j][1]) for j in sorted(set(v.J)|set(v.test)))
    if v.i is None:
        args = (v.A._hot_table,v.B._hot_table)
    else:
        args = (tuple((k,P.L[v.i][k][2]) for k in P.letters[v.i]),)
    cnt['arguments'] += sum(map(len,args))
    key = ('gates-1',P.h,v.i,v.U,v.E,v.must,v.J,caps,args)
    saved = old.get(key) if report['same_seats'] else None
    if saved is None:
        v._hot_pending = (key,P.meter.c['joins'])
        cnt['rebuilt'].append(v.pos)
        cnt['lookup_ns'] += tick()-t
        return False
    cnt['hits'].append(v.pos)
    entries, joins = saved
    cnt['skipped'] += joins
    cnt['entries'] += len(entries)
    v.table = []
    for A,E,R,terms in entries:
        v.table.append((A,E,dict(R),len(P.gates)))
        P.gates.append(list(terms))
    v._hot_table = _interface(v)
    fresh[key] = saved
    cnt['lookup_ns'] += tick()-t
    return True


def save_gate(P,v,hot):
    """Call once after the bucket loop on misses."""
    t = tick()
    _,fresh,report = hot
    cnt = report['gates']
    key,before = v._hot_pending
    del v._hot_pending
    v._hot_table = _interface(v)
    entries = tuple((A,E,R,tuple(P.gates[u])) for A,E,R,u in v._hot_table)
    fresh[key] = (entries,P.meter.c['joins']-before)
    cnt['entries'] += len(entries)
    cnt['store_ns'] += tick()-t
