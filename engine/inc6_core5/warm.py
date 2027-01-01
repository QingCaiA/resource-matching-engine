"""One generation. No user-provided cache entries. A key contains the full live arc subsequence."""
from collections import defaultdict
import sys
from fractions import Fraction as Q
from .uc_contract import blob
from .compile_paths import flood

def key(d,s,t):
    G=defaultdict(set);B=defaultdict(set)
    arcs=[e for e in d['arcs'] if e['src']!=t and e['dst']!=s]
    for e in arcs:
        G[e['src']].add(e['dst']);B[e['dst']].add(e['src'])
    V=flood(s,G)&flood(t,B)
    return blob([s,t,[e for e in arcs if e['src'] in V and e['dst'] in V]])

def menus(d,meter,cache,report,clock):
    from .compile_paths import routes
    old,fresh=cache
    out=[]
    for i,(s,t) in enumerate(d['demands']):
        k=key(d,s,t)
        x=fresh.get(k,old.get(k))
        clock('cache_lookup')
        if x is None:
            x=routes(d,s,t,meter)
            report['rebuilt'].append(i)
            clock('route_compile')
        else:report['hits'].append(i)
        fresh[k]=x
        out.append(x)
    return tuple(zip(*out))

def footprint(z):
    stack=[z];seen=set();n=0
    while stack:
        x=stack.pop()
        if id(x) in seen:continue
        seen.add(id(x));n+=sys.getsizeof(x)
        if isinstance(x,dict):stack.extend(x.keys());stack.extend(x.values())
        if isinstance(x,(list,tuple,frozenset)):stack.extend(x)
        if isinstance(x,Q):stack.extend([x.numerator,x.denominator])
    return n*8
