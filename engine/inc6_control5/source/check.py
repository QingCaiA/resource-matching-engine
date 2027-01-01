"""Certificate interpreter. Does not import the producer or any solver."""
from copy import deepcopy
from .schema import parse, topology, guard, need, fields, validate_input

def arc_move(q,u,v,bit,close,s,t):
    degrees,blocks=q
    D=dict(degrees); parts=set(blocks)
    if bit:
        if D.get(u,0)&2 or D.get(v,0)&1 or u==t or v==s: return
        if any(u in B and v in B for B in parts): return
        D[u]=D.get(u,0)+2; D[v]=D.get(v,0)+1
        # Undirected components; forget vertices of degree two in the partition.
        group={u,v}
        for B in blocks:
            if B&{u,v}:
                parts.remove(B); group.update(B)
        ends=frozenset(x for x in group if D[x]!=3)
        need(len(ends)==2,"forest invariant")
        parts.add(ends)
    for w in close:
        if w==s or w==t:
            if D.get(w)!=(2 if w==s else 1): return
        elif D.pop(w,0) not in (0,3): return
    return frozenset(D.items()),frozenset(parts)

def inspect(k,b,c,budget):
    if k=="options":
        need(c is None,"unexpected option diagram")
        return budget
    fields(c,"layers final")
    P=topology(k,b)
    need(type(c["layers"]) is list and len(P)==len(c["layers"]),"edge coverage")
    path=k=="paths"
    mandatory=set() if path else set(b.get("inside",b.get("staff")))
    counts={}
    for endpoints in P:
        for v in endpoints: counts[v]=counts.get(v,0)+1
    seen=set()
    now=[(frozenset(),frozenset())] if path else [frozenset()]
    for layer,(u,v) in zip(c["layers"],P):
        budget-=len(now);guard(budget>=0,"proof state budget")
        need(type(layer) is list and len(layer)==len(now),"incomplete branching")
        new={u,v}-seen; seen.update(new)
        counts[u]-=1;counts[v]-=1
        close={x for x in [u,v] if counts[x]==0}
        computed={}; ids={}
        for q,children in zip(now,layer):
            need(type(children) is list and len(children)==2,"skip and take")
            for bit,z in enumerate(children):
                need(type(z) is int and z>=-1,"state id")
                if path:
                    dest=arc_move(q,u,v,bit,close,*b["demand"])
                else:
                    # Complementary state: vertices still free in the active cut.
                    free=q|new
                    choice={u,v} if bit else set()
                    dest=free-choice-close if choice<=free and not (free-choice)&close&mandatory else None
                if dest is None:
                    need(z==-1,"forbidden branch")
                else:
                    need(z>=0 and computed.setdefault(z,dest)==dest and ids.setdefault(dest,z)==z,
                         "omission, inconsistent merge or duplicate state")
        need(set(computed)==set(range(len(computed))),"state numbering")
        now=[computed[j] for j in range(len(computed))]
    fin=c["final"]
    need(type(fin) is list and len(now)==len(fin),"terminal count")
    for q,ok in zip(now,fin):
        if path:
            s,t=b["demand"]
            yes=dict(q[0])=={s:2,t:1} and q[1]=={frozenset([s,t])}
        else: yes=not q and mandatory<=seen
        need(type(ok) is int and ok==int(yes),"wrong terminal")
    return budget

def action(k,b,j):
    if k=="paths":
        a=b["arcs"][j]
        U=[] if a.get("channel") is None else [a["channel"]]
        return U,a["cost"],a["weight"],[a]
    if k=="options":
        a=b["options"][j]
        return a.get("use",[]),a["cost"],a["weight"],[a]
    e=b.get("offers",b.get("edges"))[j]
    r,u,v,c,w=e
    exposed=set(b.get("slots",b.get("ports")))&{u,v}
    signal=b.get("signals",{})
    extra=b.get("edge_signals",{}).get(r,{})
    return sorted(exposed|set(extra.get("use",[]))),c,w,[extra]+[signal.get(x,{}) for x in exposed]

def circuit(leaves,f,limit):
    arcs=[]; demands=[]
    for i,((k,b),cert) in enumerate(zip(leaves,f["cuts"])):
        start=f"{i}/0/0"; end=f"{i}/end"; demands.append([start,end])
        def edge(src,dst,j,x,bit,payload):
            U,c,w,L=payload
            effects={key:sorted({v for z in L for v in z.get(key,[])}) for key in ("fail","cool","tasks")}
            for t,r in enumerate(U or [None]):
                guard(len(arcs)<limit,"target arc budget")
                rid=f"{i}.{j}.{x}.{bit}.{t}"
                head=dst if t+1>=len(U) else "via/"+rid
                row=dict(id=rid,src=src,dst=head,cost=c if t==0 else 0,weight=w if t==0 else 1)
                if r is not None: row["channel"]=r
                if t==0: row.update(effects)
                arcs.append(row);src=head
        if k=="options":
            for j in range(len(b["options"])): edge(start,end,j,0,1,action(k,b,j))
            continue
        neutral=([],0,1,[])
        for j,layer in enumerate(cert["layers"]):
            data=action(k,b,j)
            for x,pair in enumerate(layer):
                for bit,y in enumerate(pair):
                    if y>=0: edge(f"{i}/{j}/{x}",f"{i}/{j+1}/{y}",j,x,bit,data if bit else neutral)
        j=len(cert["layers"])
        for x,ok in enumerate(cert["final"]):
            if ok: edge(f"{i}/{j}/{x}",end,j,x,0,neutral)
    return arcs,demands

def verify_front(d,f,*,limit=40000,arc_limit=120000):
    h,leaves=parse(d)
    if f=={"format":"native-1"}:
        need(d["domain"]=="paths","fake identity")
        guard(len(d["arcs"])<=arc_limit,"native arc budget")
        return dict(h,arcs=deepcopy(d["arcs"]),demands=deepcopy(d["demands"]))
    fields(f,"format cuts")
    need(f["format"]=="branch-1" and type(f["cuts"]) is list and len(f["cuts"])==len(leaves),"format")
    for (k,b),c in zip(leaves,f["cuts"]):
        limit=inspect(k,b,c,limit)
    arcs,demands=circuit(leaves,f,arc_limit)
    p=dict(h,arcs=arcs,demands=demands)
    validate_input(p)
    return p
