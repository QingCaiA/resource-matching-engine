"""Independent right-to-left score lists. Equal scores remain distinct."""
from .raw_audit import _reach
from .hz_common import ordkey, Q, Z, need
from collections import defaultdict
from heapq import nsmallest

def suffix(d,s,t,h,mon):
    adj=defaultdict(set); back=defaultdict(set); incoming=defaultdict(list)
    for a in d['arcs']:
        u,v=a['src'],a['dst']
        if u==t or v==s: continue
        adj[u].add(v); back[v].add(u)
        incoming[v].append(a)
    vertices=_reach(adj,s)&_reach(back,t)
    parts={}; order=[]
    for v in vertices:
        if v in parts: continue
        down=_reach(adj,v)&vertices
        part=frozenset(down&_reach(back,v))
        order.append((len(down),part))
        for w in part: parts[w]=part
    D={part:defaultdict(list) for _,part in order}
    result=defaultdict(list)
    if t in vertices: D[parts[t]][t,frozenset([t]),Z,Z,Z,Z]=[Q(0)]
    for _,part in sorted(order,key=lambda x:x[0]):
        todo=D[part]
        while todo:
            after=defaultdict(list)
            for (v,walk,U,F,C,E),xs in todo.items():
                costs=nsmallest(h,xs)
                if v==s:
                    result[U,F,C,E].extend(costs)
                    continue
                for a in incoming[v]:
                    mon.pay(len(costs))
                    z=a.get('channel'); u=a['src']
                    if u not in vertices or u in walk or z in U: continue
                    add=after if u in part else D[parts[u]]
                    key=(u,(walk if u in part else Z)|{u},U if z is None else U|{z},
                         F.union(a.get('fail',())),C.union(a.get('cool',())),E.union(a.get('tasks',())))
                    add[key].extend(x+Q(a['cost']) for x in costs)
            todo=after
    return {k:nsmallest(h,a) for k,a in result.items()}

def choices(R,h):
    for v in R.nodes:
        if v.children: continue
        L=R.L[v.ix]
        if R.clones:
            prices=suffix(R.d,*R.d['demands'][v.ix],h,R.mon)
            need(set(prices)==set(L) and all(len(p)==min(h,L[k][0]) and p[0]==L[k][2]
                                            for k,p in prices.items()),'multiplicity')
        else: prices={k:[L[k][2]] for k in L}
        v.L=[(k,c) for k in sorted(prices,key=ordkey) for c in prices[k]]
