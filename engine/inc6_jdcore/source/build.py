"""Producer of dense local skip/take graphs. No selection or price comparisons."""
from .schema import parse, topology, guard, Unsupported

def route(state,u,v,kill,take,s,t):
    # Each nontrivial segment is represented by its exposed tail and head.
    pairs,full=state; P=dict(pairs)
    if take:
        if u==t or v==s or u in full or v in full or u in P or v in P.values(): return
        a=next((x for x in P if P[x]==u),u)
        if a==v: return  # closes a cycle
        z=P.pop(v,v)
        if a!=u: full=full|{u}
        if z!=v: full=full|{v}
        P[a]=z
    for w in kill:
        if w in P and w!=s or w in P.values() and w!=t: return
        if w==s and w not in P or w==t and w not in P.values(): return
    return tuple(sorted(P.items())),full-kill

def prove(d,front="auto",limit=40000):
    _,L=parse(d)
    if front not in ("auto","implicit","frontier"): raise Unsupported("front")
    if d["domain"]=="paths" and front!="frontier": return dict(format="native-1")
    cuts=[]
    for k,b in L:
        if k=="options":
            cuts.append(None);continue
        path=k=="paths"
        G=topology(k,b)
        last={v:j for j,pair in enumerate(G) for v in pair}
        I=set() if path else set(b["staff" if k=="schedule" else "inside"])
        init=((),frozenset()) if path else frozenset()
        now=[init]; transitions=[]
        for j,(u,v) in enumerate(G):
            kill={a for a in (u,v) if last[a]==j}
            layer=[]; after={}
            limit-=len(now)
            guard(limit>=0,"frontier states")
            for state in now:
                sons=[]
                for bit in [0,1]:
                    if path:
                        nxt=route(state,u,v,kill,bit,*b["demand"])
                    else:
                        pair={u,v} if bit else set()
                        used=state|pair
                        nxt=None if (state&pair or not I&kill<=used) else used-kill
                    sons.append(-1 if nxt is None else after.setdefault(nxt,len(after)))
                layer.append(sons)
            now=list(after)
            transitions.append(layer)
        accept=[int(a==((tuple(b["demand"]),),frozenset()) if path else I<=last.keys()) for a in now]
        cuts.append(dict(layers=transitions,final=accept))
    return dict(format="branch-1",cuts=cuts)
