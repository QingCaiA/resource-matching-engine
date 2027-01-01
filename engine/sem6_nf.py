"""SEM6. Validated source -> private serial paths. No search modules."""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations
from math import prod
import base5 as E
from core5.uc_contract import need, num, blob, names, fields
from core5.source.codec import raw_leaf

class Keep(Exception):
    """Local criterion did not fire. Retain the validated source."""

def exact(x):
    q=num(x)
    return int(q) if q.denominator==1 else str(q)

def clean(d,rule):
    # Only after the entire grammar has been checked, including every unused edge.
    x=deepcopy(dict(d,rule=rule))
    x.pop("tree",None)                       # planning hint, not rank-order source
    if x.get("B") is None: x.pop("B",None)
    else: x["B"]=exact(x["B"])
    if not x.get("must"): x.pop("must",None)
    else: x["must"].sort()
    R=x["rule"]
    R["initial"].sort()
    for L in R["layers"]:
        for z in L:
            for e in z["edges"]:
                if not num(e.get("fee",0)): e.pop("fee",None)
                else: e["fee"]=exact(e["fee"])
                for k in ("fail","cool"):
                    if k in e: e[k].sort()  # explicit [] is an equality test
    for ps in x["eligible"].values(): ps.sort()
    def effect(z):
        for k in ("fail","cool","tasks","use"):
            if not z.get(k): z.pop(k,None)
            else: z[k].sort()
    def leaf(k,b):
        if k in ("paths","options"):
            rows=b["arcs" if k=="paths" else "options"]
            for a in rows:
                for j in ("cost","weight"): a[j]=exact(a[j])
                if a.get("channel") is None: a.pop("channel",None)
                effect(a)
            rows.sort(key=lambda a:a["id"] if k=="paths" else a["ids"])
        else:
            for e in b.get("edges",b.get("offers")): e[3:]=map(exact,e[3:])
            for k0 in ("signals","edge_signals"):
                for eff in b.get(k0,{}).values(): effect(eff)
    tag=x["domain"]
    if tag=="paths": leaf(tag,x)
    else:
        for b in x[dict(mixed="leaves",schedule="teams").get(tag,"blocks")]:
            leaf(b.get("kind",tag),b)
    return x

def orient(d):
    # Only permute a fully initialised, terminal layer, with no incoming edges.
    L=d["rule"]["layers"]; B=d["bans"]
    if (len(L)==1 and len(B)==len(L[0])==2 and d["rule"]["initial"]==[0,1]
            and {s["ban"] for s in L[0]}==set(B)):
        by={s["ban"]:s for s in L[0]}
        L[0]=[by[k] for k in B]

def canonical_groups(H,groups,dims,stats,check):
    if H==0: return []
    if any(b==0 for _,b in groups): return [[[0],0]]
    G={}; fixed=set()
    for I,b in groups:
        if b>=H: continue
        S=frozenset(i for i in I if dims is None or dims[i]>1)
        if not S: continue
        if b==1: fixed.update(S)
        else: G[S]=min(G.get(S,H),b)
    D={}
    for I,b in G.items():
        S=I-fixed
        if S: D[S]=min(D.get(S,H),b)
    def key(p): return p[1],sorted(p[0])
    if len(D)<=256:
        for I,b in sorted(list(D.items()),key=key,reverse=True):
            if any(I<J and k<=b for J,k in D.items()):
                del D[I]; continue
            if dims is None or len(dims)>48 or b>7 or len(D)>32: continue
            if stats["cap_steps"]>=16000: continue
            from sem6_caps import decide,verify_yes
            other=[[sorted(J),k] for J,k in sorted(D.items(),key=key) if I!=J]
            budget=min(3000,16000-stats["cap_steps"])
            p=dims,H,other,[sorted(I),b]
            ans=decide(*p,budget=budget)
            stats["cap_steps"]+=ans["spent"]
            if ans["status"]=="yes":
                if check: need(verify_yes(*p,budget=budget),"projection implication")
                del D[I]; stats["cap_drop"]+=1
            elif ans["status"]=="unknown": stats["cap_unknown"]+=1
    if fixed: D[frozenset(fixed)]=1
    return [[sorted(I),b] for I,b in sorted(D.items(),key=key)]

def path_words(pairs,arcs,check):
    ends=[x for pair in pairs for x in pair]
    if len(set(ends))!=len(ends): raise Keep("shared terminals")
    used=set(); vertices=set(ends); graph=defaultdict(list)
    for a in arcs: graph[a["dst" if check else "src"]].append(a)
    out=[]
    for s,t in pairs:
        root,goal=(t,s) if check else (s,t)
        rows=[]
        for a in graph[root]:
            ids=[]
            while True:
                if a["id"] in used: raise Keep("arc overlap")
                ids.append(a["id"]); used.add(a["id"])
                x=a["src" if check else "dst"]
                if x==goal: break
                if x in vertices or len(graph[x])!=1: raise Keep("non-private path")
                vertices.add(x); a=graph[x][0]
            rows.append(ids[::-1] if check else ids)
        out.append(sorted(rows))
    if len(used)!=len(arcs): raise Keep("uncovered arc")
    return out

def components(b,check):
    edge=b.get("edges",b.get("offers"))
    inside=set(b.get("inside",b.get("staff")))
    if check:
        parent={}
        def root(u):
            while parent.setdefault(u,u)!=u:
                parent[u]=parent[parent[u]];u=parent[u]
            return u
        for _,u,v,*_ in edge: parent[root(u)]=root(v)
        lab={v:root(v) for v in list(parent)}
    else:
        G=defaultdict(set)
        for _,u,v,*_ in edge: G[u].add(v); G[v].add(u)
        lab={}
        for v in G:
            if v in lab: continue
            q=[v]; lab[v]=v
            for u in q:
                for w in G[u]:
                    if w not in lab: q.append(w); lab[w]=v
    if not inside<=lab.keys() or not edge: raise Keep("empty or isolated")
    C=defaultdict(list)
    for e in edge: C[lab[e[1]]].append(e)
    for edges in sorted(C.values(),key=lambda L:min(e[0] for e in L)):
        V={x for e in edges for x in e[1:3]}
        part=inside&V
        if "edges" in b: sub=dict(b,inside=sorted(part),edges=edges)
        else: sub=dict(b,staff=sorted(part),offers=edges)
        yield sub,edges,part

def edge_words(edges,inside,check,stats):
    if len(inside)==1 and all(next(iter(inside)) in e[1:3] for e in edges):
        stats["local_bound"]+=len(edges)
        if stats["local_bound"]>50000: raise Keep("local work")
        return [[e[0]] for e in edges]
    if len(edges)>10: raise Keep("large component")
    stats["local_bound"]+=1<<len(edges)
    if stats["local_bound"]>50000: raise Keep("local work")
    if check:
        return [[e[0] for e in group] for n in range(len(edges)+1)
            for group in combinations(edges,n)
            if len(V:={x for e in group for x in e[1:3]})==2*n and inside<=V]
    def visit(i,taken,ids):
        if i==len(edges):
            if inside<=taken: yield ids
            return
        yield from visit(i+1,taken,ids)
        r,u,v,_,_=edges[i]
        if u not in taken and v not in taken: yield from visit(i+1,taken|{u,v},ids+[r])
    return list(visit(0,set(),[]))

def option(k,b,ids,check):
    if check:
        try: _,(U,F0,K,T),w,c=raw_leaf(k,b,ids)
        except ValueError as err:
            if str(err)=="distinct names" and k in ("schedule","matching","paths"):
                return   # only duplicate resources possible on validated local words
            raise
    else:
        uses=[]; F0=set();K=set();T=set(); w=F(1);c=F(0)
        def add(z):
            nonlocal w,c
            w*=num(z.get("weight",1)); c+=num(z.get("cost",0))
            uses.extend(z.get("use",[]))
            if z.get("channel") is not None: uses.append(z["channel"])
            for s,t in zip((F0,K,T),("fail","cool","tasks")): s.update(z.get(t,[]))
        if k=="paths":
            look={a["id"]:a for a in b["arcs"]}
            for name in ids: add(look[name])
        elif k=="options":
            add(next(z for z in b["options"] if z["ids"]==ids))
        else:
            P=set(b.get("ports",b.get("slots")))
            for r,u,v,c0,w0 in b.get("edges",b.get("offers")):
                if r not in ids: continue
                w*=num(w0); c+=num(c0)
                add(b.get("edge_signals",{}).get(r,{}))
                for x in P&{u,v}:
                    uses.append(x); add(b.get("signals",{}).get(x,{}))
        U=set(uses)
        if len(U)!=len(uses): return
    return dict(ids=ids,use=sorted(U),fail=sorted(F0),cool=sorted(K),tasks=sorted(T),
                weight=exact(str(w)),cost=exact(str(c)))

def factorize(d,L,check,stats):
    out=[]; work=0
    def push(i,k,b,rows):
        nonlocal work
        n=len(b.get("arcs",b.get("edges",b.get("offers",b.get("options",[])))))
        work+=max(n,1)*len(rows)
        if work>1500000: raise Keep("payload work")
        choices=[z for ids in rows if (z:=option(k,b,ids,check)) is not None]
        if not choices: raise Keep("empty menu")
        choices.sort(key=lambda z:(blob({k:v for k,v in z.items() if k!="ids"}),z["ids"]))
        out.append([i,choices])
    if d["domain"]=="paths":
        W=path_words(d["demands"],d["arcs"],check)
        for i,((k,b),rows) in enumerate(zip(L,W)): push(i,k,b,rows)
    else:
        for i,(k,b) in enumerate(L):
            if k=="options": push(i,k,b,[z["ids"] for z in b["options"]])
            elif k=="paths": push(i,k,b,path_words([b["demand"]],b["arcs"],check)[0])
            else:
                for sub,edges,part in components(b,check):
                    push(i,k,sub,edge_words(edges,part,check,stats))
    if len(out)>4000: raise Keep("too many factors")
    stats["payload_pairs"]=work
    return out

def serial(h,L,factors,special,stats,check):
    use=defaultdict(set); forced=set(); incid=defaultdict(list)
    for j,(i,opts) in enumerate(factors):
        incid[i].append(j)
        forced.update(set.intersection(*(set(z['use']) for z in opts)))
        for z in opts:
            for x in z["use"]: use[x].add(j)
    must=set(h.get("must",[]))-forced
    private={x for x,J in use.items() if len(J)==1 and x not in must}
    stats.update(forced=len(forced&set(h.get("must",[]))),private=len(private))
    if must: h["must"]=sorted(must)
    else: h.pop("must",None)
    for i,opts in factors:
        for z in opts: z["use"]=[x for x in z["use"] if x not in private]
    dims=[len(L0) for _,L0 in factors]
    if len(factors)*len(h.get("limits",[]))>500000: raise Keep("projection incidence")
    G=[[[j for i in I for j in incid[i]],b] for I,b in h.get("limits",[])]
    G=canonical_groups(h["H"],G,dims,stats,check)
    buckets=defaultdict(list)
    for j in range(len(factors)): buckets[tuple(k for k,(I,b) in enumerate(G) if j in I)].append(j)
    def silent(j):
        return all(not any(z[k] for k in ("use","tasks","fail","cool")) for z in factors[j][1])
    groups=[]
    for sig,J in buckets.items():
        if not special:
            groups.extend([j] for j in J)
            continue
        quiet=[j for j in J if silent(j)]
        active=[j for j in J if not silent(j)]
        groups.append(quiet+active[:1])
        groups.extend([j] for j in active[1:])
    groups.sort(key=min)
    owner={j:i for i,J in enumerate(groups) for j in J}
    h["limits"]=[[sorted({owner[j] for j in I}),b] for I,b in G]
    if check:
        for (S,b),(Z,c) in zip(G,h["limits"]):
            need(b==c and set(S)=={j for i in Z for j in groups[i]},"projection split")
    arcs=[];dem=[]; words=[]
    for i,J in enumerate(groups):
        vertex=lambda k:f"v{i}.{k}"
        dem.append([vertex(0),vertex(len(J))])
        for k,j in enumerate(J):
            source,opts=factors[j]; choices=[]
            for m,z in enumerate(opts):
                path=[]; u=vertex(k); ports=z["use"] or [None]
                for t,x in enumerate(ports):
                    name=f"{j}.{m}.{t}"; v=vertex(k+1) if t==len(ports)-1 else "u"+name
                    e=dict(id=name,src=u,dst=v,weight=z["weight"] if not t else 1,cost=z["cost"] if not t else 0)
                    if x is not None: e["channel"]=x
                    if not t:
                        e.update({key:z[key] for key in ("fail","cool","tasks") if z[key]})
                    path.append(name); arcs.append(e);u=v
                choices.append([z["ids"],path])
            words.append([i,source,choices])
    stats.update(factors=len(factors),arcs=len(arcs),chains=len(groups))
    return dict(h,arcs=arcs,demands=dem),words

def orient_dual(d):
    # Try both orientations only on the exact finite private-chain grammar.
    from conflict5.chains import identify
    for flip in (False,True):
        if flip and len(d["bans"])!=2: break
        v=deepcopy(d) if flip else d
        if flip: v["bans"].reverse()
        orient(v)
        try: identify(v)
        except (E.graph.Unsupported,E.graph.Limit,ValueError,KeyError,TypeError,IndexError): continue
        return v
    return None

def derive(raw,check=False):
    src,rule,r=E.unpack(raw)
    orig=raw.get("problem",raw)
    stats=dict(cap_steps=0,cap_drop=0,cap_unknown=0,local_bound=0)
    words=[]; tag=src["domain"]
    if orig.get("domain")=="conflict-1" or orig.get("kind")=="pivot-v1":
        kind="verbatim"; target=deepcopy(raw);L=[]
    else:
        h,L=E.schema.parse(src)
        special=E.special(src,r)
        x=clean(src,rule)
        x["limits"]=canonical_groups(src["H"],src.get("limits",[]),None,stats,check)
        if not special: orient(x)
        req=deepcopy(r)
        for t in ("histories","originals"): req.pop(t,None)
        kind="literal"
        # Avoid converting an unsupported negative arc into an admissible total-price path.
        if r.get("mode")=="total":
            for k,b in L[:1] if tag=="paths" else L:
                costs=([a["cost"] for a in b["arcs"]] if k=="paths" else
                       [a["cost"] for a in b["options"]] if k=="options" else
                       [a[3] for a in b.get("edges",b.get("offers"))])
                if any(num(v)<0 for v in costs): raise E.Unsupported("negative atom in total mode")
        if tag!="paths" or (not special and len(rule["layers"])==1 and src["H"] in (1,2)):
            try:
                F0=factorize(src,L,check,stats)
                head={k:v for k,v in x.items() if k not in ("arcs","demands","leaves","teams","blocks")}
                head["domain"]="paths"
                y,W=serial(head,L,F0,special,stats,check)
                v=orient_dual(y) if not special and len(rule["layers"])==1 and y["H"] in (1,2) else None
                if v is not None or tag!="paths":
                    x=v if v is not None else y
                    words=W;kind="serial"
            except Keep:
                stats={"kept":True} # sufficient criterion failed, no partial rewrite
        target=dict(problem=x,request=req)
    E.unpack(target)
    cert=dict(format="SEM6/1",kind=kind,source=E.digest(raw),target=E.digest(target),
              dictionary=E.digest(words),stats=stats)
    return target,cert,(L,words)
