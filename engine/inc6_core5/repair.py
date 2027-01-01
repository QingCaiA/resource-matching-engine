"""Warm root trials, replay of real choices, per-root fallback. No external cache reads."""
from fractions import Fraction as Q
from collections import Counter
from math import floor
from time import perf_counter_ns as now
from .protocol import token,unit,Meter,Inconclusive,Limit
from .uc_contract import need,blob
from .check import verify_slice
from .prices import Slice,Transfer
from .solve import refute
from .decide import positive
from .hidden import Game
from .build import restore

def static(audit,K):
    k=len(K);tests={};F=[None]*k
    for col in audit:
        mask=sum(1<<j for j,(_,f,c) in enumerate(K) if col["ban"] not in f and not c.intersection(col["y"]))
        if bool(mask)!=(col["cost"] is not None):return None
        if mask:
            b=Q(col["cost"])
            if tests.setdefault(mask,b)!=b:return None
            for j in range(k):
                if mask>>j&1 and (F[j] is None or b>F[j]):F[j]=b
    x=positive(audit,K,F)
    if x:return tests,x

def remember(P,pick):
    if pick is None:return None
    saved={}
    def visit(p):
        t=p[1]
        if t[0]=="L":
            saved[t[1]]=tuple(P.letters[t[1]][j] for j in t[2])
        else:visit(p[2]);visit(p[3])
    visit(pick)
    return saved

def replay(G,P,words):
    if words is None or len(words)!=len(P.L):return
    ptr={}
    for u in G.seq:
        for t in G.edges[u]:
            G.m("repair_edges")
            if t[0]=="L":
                if words.get(t[1])==tuple(P.letters[t[1]][j] for j in t[2]):
                    ptr[u]=(t[3],t)
                    break
            elif t[1] in ptr and t[2] in ptr:
                a,b=ptr[t[1]],ptr[t[2]]
                ptr[u]=(tuple(x+y for x,y in zip(a[0],b[0])),t,a,b)
                break
    return ptr.get(G.root)

def produce(P,method,mode,cache,prior,clock):
    d=P.d;meter=P.meter
    U=unit(d);cap=None if P.bound is None else floor(P.bound*U)
    roots=[]
    for u,A in P.roots.items():
        labels=sorted(set(A),key=token)
        if list(A)==labels+[labels[-1]]*(P.h-len(labels)):roots.append((len(labels),u,tuple(labels)))
    roots.sort()
    ledger=blob(P.audit)
    tests_by={}
    clock("root_static")
    best=None;new={};winning=None;recovered=None;proofs=[]
    trials=Counter();phases=Counter();log=[]
    old=prior.get("evidence",{})
    for k,u,K in roots:
        if best and k>best[0]:break
        tests_by[K]=cache.fetch("static",K,(K,ledger),lambda:static(P.audit,K))
        if tests_by[K] is None:
            proofs.append([u,"mass"])
            continue
        stamp=now()
        tests,x=tests_by[K]
        G=Slice(P,u,k,U)
        game=cache.fetch("game",K,(K,blob(d["rule"]),U),lambda:Game(d["rule"],K,U,meter))
        def valid(c):
            return all(min(v for j,v in enumerate(c) if mask>>j&1)==b*U for mask,b in tests.items())
        def single(v):return G.minimum(u,v)
        def exclusion(low,limit,dual):
            for mask,b in tests.items():
                if all(low(tuple(int(i==j) for i in range(k)))>b*U for j in range(k) if mask>>j&1):
                    return ["column",mask]
            for q in range(1,2+int(dual)):
                tree=refute(d,K,U,limit,low,q,meter)
                if tree is not None:return ["play",q,tree]
        phases["game_and_slice"]+=now()-stamp
        top=best[1]-1 if best else cap
        sol=None;entry=None;event=dict(root=u,k=k)
        def cut():return sol[0]-1 if sol else top
        if K in old:
            stamp=now()
            if K==prior.get("winner") and game.start:
                cand=replay(G,P,prior.get("words"))
                if cand and valid(cand[0]):
                    v=game.eval(cand[0])
                    if v is not None and (top is None or v<=top):
                        sol=v,cand
                        event["rebound"]=str(Q(v,U))
            replayed=[u,*old[K]]
            probe=Meter(meter.limits)
            try:
                threshold=None if cut() is None else Q(cut(),U)
                verify_slice(d,u,K,P.gates,tests,threshold,replayed,probe)
                entry=replayed;event["route"]="reproved"
            except (Limit,ValueError,IndexError,KeyError,TypeError,StopIteration) as e:
                event["failed"]=str(e)
            trials.update(probe.c)
            for name,n in probe.c.items():
                if name in ("trials","steps"):meter(name,n)
                elif name=="width":meter.peak(name,n)
            phases["probe"]+=now()-stamp
        if entry is None:
            # No acceptance by a stale color, no unproved estimate replaces a real upper bound.
            fallback=K in old
            action="fallback" if fallback else "search"
            stamp=now()
            if method=="pair" or not game.start:
                meter("anchor_roots")
                if game.start:
                    hit=G.anchors(game,valid,cut())
                    if hit:sol=hit
                phases[action]+=now()-stamp;stamp=now()
                z=exclusion(single,cut(),True)
                if z is not None:entry=[u,"one",None,[z]]
                elif mode=="pair":raise Inconclusive("joint directional bounds insufficient")
                else:meter("symbolic_refinements")
                phases["issue"]+=now()-stamp;stamp=now()
            if entry is None:
                meter("rank_roots")
                alg=Transfer(G,game,tests,U)
                better,neg=alg.search(cut())
                if better:sol=better
                phases[action]+=now()-stamp;stamp=now()
                if neg is None:
                    why=exclusion(single,cut(),False)
                    need(why is not None,"missing coordinate exclusion")
                    entry=[u,"one",None,[why]]
                else:
                    maps,count=neg
                    low=alg.lower_bills(maps)
                    reasons=[exclusion(lambda f:low(f)[z],cut(),False) for z in range(count)]
                    low.cache_clear()
                    need(all(z is not None for z in reasons),"lost reason")
                    entry=[u,"rank",maps,reasons]
                phases["issue"]+=now()-stamp
            event["route"]=action
        log.append(event)
        new[K]=entry[1:];proofs.append(entry)
        if sol:
            best=k,sol[0];winning=K
            recovered=sol[1],K,x,game,U
        G.minimum.cache_clear()
    clock("pricing_total")
    a=dict(n=P.n,audit=P.audit,plan=None,archive=[])
    if recovered:a["archive"],a["plan"]=restore(P,*recovered)
    p=dict(format="BINARY-4",arity=P.h,obligations=proofs)
    state=dict(evidence=new,winner=winning,words=remember(P,recovered[0] if recovered else None))
    clock("restore")
    info=dict(unit=U,arity=P.h,gates=len(P.gates),branches=sum(map(len,P.gates)),roots=len(roots),
              root_log=log,pricing_ns_inside=dict(phases),recheck_work=dict(trials))
    return a,p,state,info
