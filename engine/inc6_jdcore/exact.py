"""Exhaustive joint optimizer for fixed answers. Never calls the table solver."""
from fractions import Fraction as Q
from math import floor
from time import perf_counter_ns as now
from .plan import splits
from .protocol import unit,token,Meter,Limit
from .uc_contract import blob,need
from .compile_paths import routes
from .build import build
from .decide import positive
from .prices import Slice
from .hidden import Game
from .modular import choose

def trees(I):
    if not I&(I-1):
        yield I.bit_length()-1
    for A,B in splits(I):
        for t in trees(A):
            for s in trees(B):yield [t,s]

def onetree(d,a,P,workload,brute):
    U=unit(d)
    last=len(a['archive']) if a['plan'] else P.h
    cap=None if P.bound is None else floor(P.bound*U)
    obs=[];terms=0;profiles=[]
    for u,A in P.roots.items():
        K=sorted(set(A),key=token);k=len(K)
        if k>last or list(A)!=K+[K[-1]]*(P.h-k):continue
        F=[None]*k
        for col in P.audit:
            for j,(_,f,y) in enumerate(K):
                if col['ban'] not in f and y.isdisjoint(col['y']):
                    if col['cost'] is None:raise ValueError('impossible empty history')
                    v=Q(col['cost'])
                    F[j]=v if F[j] is None else max(F[j],v)
        if not positive(P.audit,K,F):
            obs.append((k,u,[u,'mass']))
            continue
        limit=int(Q(a['plan']['value'])*U)-1 if a['plan'] and k==last else cap
        G=Slice(P,u,k,U)
        game=Game(d['rule'],K,U,P.meter)
        opt,log=choose(G,game,limit,workload,exact=True,brute=brute)
        if opt is None:return None
        _,entry,info=opt
        terms+=info['terms']
        profiles.append([u,info,log])
        obs.append((k,u,entry))
    p=dict(format='BINARY-4',arity=P.h,obligations=[x[-1] for x in sorted(obs)])
    return p,terms,profiles

def optimize(d,a,wrap,workload,limits=None,brute=False):
    t=now();n=len(d['demands'])
    if n>5 or (brute and n>3):raise Limit('joint exact n')
    if len(d['rule']['layers'])!=1:raise ValueError('joint exact one day')
    c,w=workload
    meter=Meter(limits)
    prep=tuple(zip(*(routes(d,*pair,meter) for pair in d['demands'])))
    best=None;log=[];count=0
    for tree in trees((1<<n)-1):
        start=meter.c['joins']
        P=build(d,tree,meter,prep)
        joins=meter.c['joins']-start
        need((P.n,P.audit)==(a['n'],a['audit']),'ledger differs')
        z=onetree(d,a,P,workload,brute)
        if z is None:
            log.append([tree,None]);continue
        core,work,profile=z
        p=wrap(tree,core)
        size=len(blob(p));score=c*(joins+work)+w*size
        log.append([tree,score,joins,work,size])
        count+=1
        if best is None or score<best[0]:best=(score,p,profile)
    return best,dict(trees=log,feasible=count,workload=workload,counts=dict(meter.c),optimization_ns=now()-t)
