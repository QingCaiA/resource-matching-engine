"""One optimization pass in length order. Counterplays are issued, never searched by the checker."""
from itertools import product
from math import floor
from fractions import Fraction as Q
from collections import defaultdict
from time import perf_counter_ns as now
from .prices import Slice,Transfer
from .hidden import Game
from .build import build,restore
from .decide import positive
from .protocol import token,unit,Inconclusive
from .uc_contract import need

def refute(d,K,U,cap,low,q,meter):
    """One observable block per copy. Every legal joint move needs a losing child."""
    r=d['rule'];layers=r['layers'];k=len(K)
    def attack(t,plays,used):
        meter('steps')
        if t==len(layers):
            if cap is not None and low(used)+sum(max(v.values()) for last,v in plays)>q*cap:return []
            return None
        layer=layers[t];parts=[]
        for last,belief in plays:
            observations=defaultdict(list)
            for s,z in belief.items():observations[layer[s]['obs']].append((layer[s],z))
            choices=[]
            for obs,group in sorted(observations.items()):
                actions={}
                for j,(_,f,c) in enumerate(K):
                    if last&c:continue
                    dst={}
                    for s,z in group:
                        if s['ban'] in f:break
                        edges=[e for e in s['edges'] if set(e.get('cool',c))==c and set(e.get('fail',f))==f]
                        if not edges:break
                        for e in edges:
                            p=e['to'];v=z+int(Q(e.get('fee',0))*U)
                            dst[p]=max(dst.get(p,v),v)
                    else:actions[j]=(c,dst)
                choices.append((obs,actions))
            parts.append(choices)
        for batch in product(*parts):
            meter('steps')
            obs,choices=zip(*batch);subs=[]
            for js in product(*choices):
                nxt=tuple(g[j] for g,j in zip(choices,js))
                child=attack(t+1,nxt,tuple(v+js.count(i) for i,v in enumerate(used)))
                if child is None:break
                subs.append(child)
            else:return [list(obs),subs]
        return None
    start=(frozenset(),{s:0 for s in r['initial']})
    return attack(0,(start,)*q,(0,)*k)

def produce(d,t,method,mode,meter,clock,menus=None):
    P=build(d,t,meter,menus)
    U=unit(d)
    clock('compile')
    roots=[]
    for u,A in P.roots.items():
        labels=sorted(set(A),key=token)
        if list(A)==labels+[labels[-1]]*(P.h-len(labels)):
            roots.append((len(labels),u,labels))
    best=None;proofs=[];recovered=None
    cap=None if P.bound is None else floor(P.bound*U)
    proof_time=0
    anchor_time=0
    refinement_time=0
    pilots=[];pilot_ns=0
    for k,u,K in sorted(roots):
        if best and k>best[0]:break
        tests={};F=[None]*k
        for col in P.audit:
            mask=sum(1<<j for j,(_,f,c) in enumerate(K) if col['ban'] not in f and not c.intersection(col['y']))
            if bool(mask)!=(col['cost'] is not None):break
            if mask:
                b=Q(col['cost'])
                if tests.setdefault(mask,b)!=b:break
                for j in range(k):
                    if (mask>>j)&1 and (F[j] is None or b>F[j]):F[j]=b
        else:
            x=positive(P.audit,K,F)
            if x:
                G=Slice(P,u,k,U)
                game=Game(d['rule'],K,U,meter)
                top=best[1]-1 if best else cap
                def valid(c):
                    return all(min(v for j,v in enumerate(c) if mask>>j&1)==b*U for mask,b in tests.items())
                def single(v):return G.minimum(u,v)
                def exclusion(low,limit,dual):
                    for mask,b in tests.items():
                        if all(low(tuple(int(i==j) for i in range(k)))>b*U for j in range(k) if mask>>j&1):
                            return ['column',mask]
                    for q in range(1,2+int(dual)):
                        tree=refute(d,K,U,limit,low,q,meter)
                        if tree is not None:return ['play',q,tree]
                entry=None;sol=None
                if method in ('pair','mod') or not game.start:
                    before=now()
                    meter('anchor_roots')
                    if game.start:sol=G.anchors(game,valid,top)
                    if method=='mod' and game.start:
                        from .face6 import balance
                        sol=balance(G,game,valid,top,sol)
                    anchor_time+=now()-before
                    stamp=now()
                    bound=sol[0]-1 if sol else top
                    if method=='mod' and game.start and bound is not None:
                        from .modular import pilot
                        entry,log=pilot(G,game,bound)
                        pilots.append(log)
                        pilot_ns+=now()-stamp
                        stamp=now()
                    z=None if entry else exclusion(single,bound,True)
                    proof_time+=now()-stamp
                    if entry is not None:pass
                    elif z is not None:entry=[u,'one',None,[z]]
                    elif mode=='pair':raise Inconclusive('joint directional lower bounds leave a possible improvement')
                    else:meter('symbolic_refinements')
                if entry is None:
                    before=now()
                    meter('rank_roots')
                    alg=Transfer(G,game,tests,U)
                    # An unresolved anchor only narrows the remaining interval.
                    better,neg=alg.search(sol[0]-1 if sol else top)
                    if method in ('pair','mod'):refinement_time+=now()-before
                    if better:sol=better
                    stamp=now()
                    limit=sol[0]-1 if sol else top
                    if neg is None:
                        why=exclusion(single,limit,False)
                        need(why is not None,'lost coordinate bound')
                        entry=[u,'one',None,[why]]
                    else:
                        maps,count=neg
                        low=alg.lower_bills(maps)
                        reasons=[exclusion(lambda f:low(f)[z],limit,False) for z in range(count)]
                        low.cache_clear()
                        need(all(z is not None for z in reasons),'lost symbolic exclusion')
                        entry=[u,'rank',maps,reasons]
                    proof_time+=now()-stamp
                proofs.append(entry)
                if sol:
                    best=k,sol[0]
                    recovered=sol[1],K,x,game,U
                G.minimum.cache_clear()
                continue
        proofs.append([u,'mass'])
    clock('search_and_issue')
    answer=dict(n=P.n,audit=P.audit,plan=None,archive=[])
    if recovered:answer['archive'],answer['plan']=restore(P,*recovered)
    cert=dict(format='BINARY-4',arity=P.h,obligations=proofs)
    clock('restore')
    data=dict(gates=len(P.gates),branches=sum(map(len,P.gates)),arity=P.h,raw_roots=len(P.roots),
              legal_order_roots=len(roots),unit=U,front=P.reports,
              structure=[v.metrics() for v in P.nodes],counterplays_ns_within_search=proof_time,
              probe_ns=anchor_time,refine_ns=refinement_time,pilots=pilots,pilot_ns=pilot_ns)
    return answer,cert,data
