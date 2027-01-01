"""Solver: mark a ban at its closing cut. Tensor powers 0/1/2 of today's menu."""
from .hz_common import *
from .compile_paths import routes, balanced, Problem, union, match
from itertools import product
def partition(items):
    labels={}
    return tuple(labels.setdefault(x,len(labels)) for x in items)


def combine(a,b):
    if a[0]&b[0]: return
    return tuple(x|y for x,y in zip(a,b))

def close(v,t):
    u,f,k,e=t
    if v.must<=u and v.seats(e): return u&v.U,f&v.F,k&v.K,e&v.E

def raw(v,copies,positions,children,mon):
    # key = (old or None, raw today tuple, was a ban marked?, position mask)
    # value = sum of products, cheapest single today price (only used for copies=1).
    h=len(positions); allmask=(1<<h)-1
    db={}
    def insert(old,today,tag,m,w,c):
        z=Z if old is None else old[2]&v.endK
        if any(z&t[2] for t in today): return
        m &= sum(1<<i for i,(_,f,k) in enumerate(positions) if not k&z)
        old=close(v,old) if old is not None else None
        if old is not None: old=(old[0],Z,old[2],old[3])
        new=tuple(close(v,t) for t in today)
        if None in new: return
        for b in [None] if tag else v.options:
            mon.pay()
            if any(b in t[1] for t in today): continue
            mask=m if b is None else m & sum(1<<i for i,x in enumerate(positions) if b not in x[1])
            key=old,new,tag or b is not None,mask
            if key in db:
                n,p=db[key]; db[key]=n+w,min(c,p)
            else: db[key]=w,c
    if v.i is not None:
        S=v.P.L[v.i]
        valid=[a for a in S if close(v,a)!=None]
        for old in [None,*valid]:
            for ts in product(valid,repeat=copies):
                mon.pay()
                w=1 if old is None else S[old][0]
                for t in ts: w*=S[t][1]
                insert(old,ts,False,allmask,w,S[ts[0]][2] if copies==1 else 0)
    else:
        A,B=children
        for (a,t,l,m),(n,p) in A:
            for (b,u,r,q),(w,c) in B:
                mon.pay()
                if (l and r) or ((a is None)!=(b is None)): continue
                old=None if a is None else combine(a,b)
                if a is not None and (old is None or close(v,old) is None): continue
                ts=tuple(combine(x,y) for x,y in zip(t,u))
                if None not in ts: insert(old,ts,l or r,m&q,n*w,p+c)
    return frozenset(db.items())

def prepare(d,mon):
    caps(d,mon)
    L=[routes(d,s,t)[0] for s,t in d["demands"]]
    tree=d.get('tree') if d.get('tree') is not None else balanced(list(range(len(L))))
    P=Problem(d,L,tree)
    F,K,P.Bans,P.guards=static_data(d,L)
    for v in P.nodes:
        def parts(S):
            def here(A):
                return A<=v.I and (v.i is not None or (A&v.A.I and A&v.B.I))
            return (frozenset(x for x,A in S.items() if v.I&A and A-v.I),
                    frozenset(x for x,A in S.items() if here(A)))
        v.F,v.endF=parts(F); v.K,v.endK=parts(K)
        v.options=(None,*sorted(v.endF))
        v.stats0=raw(v,0,(),None if v.i is not None else (v.A.stats0,v.B.stats0),mon)
        v.stats2=raw(v,2,(),None if v.i is not None else (v.A.stats2,v.B.stats2),mon)
    P.n=sum(w for (o,_,b,_),(w,_) in P.root.stats0 if o is not None and not b)
    P.square=sum(w for key,(w,_) in P.root.stats2)
    return P

def targets(data,costs,square):
    N=defaultdict(int); S=defaultdict(int); p={}
    for (_,_,_,m),(w,_) in data[0]: N[m]+=w
    for (_,_,_,m),(w,c) in data[1]:
        S[m]+=w; p[m]=min(p.get(m,c),c)
    A={m:Q(S[m],n) for m,n in N.items()}
    if sum(A[m]*S[m] for m in N)!=square: return
    for m in N:
        if min((x for i,x in enumerate(costs) if m>>i&1),default=None)!=p.get(m): return
    return weights(A,len(costs))

def tables(P,h,mon):
    pairs=list(combinations(range(h),2))
    for v in P.nodes:
        pool=defaultdict(dict); cached={}
        def offer(pos,e,divide,prices,ptr,parts,distinct):
            mon.pay()
            if any(not v.must<=r[0] for r in pos) or not v.seats(e): return
            if any(len(set(divide[j]))>b for j,b in v.test.items()): return
            # Fixed ordered coordinates. Closed names enter only through tests.
            A=tuple((u&v.U,f&v.F,k&v.K) for u,f,k in pos)
            F=tuple(f&v.endF for u,f,k in pos)
            K=tuple(k&v.endK for u,f,k in pos)
            diff=frozenset((i,j) for i,j in pairs if (F[i],K[i])!=(F[j],K[j]))
            collide=frozenset((i,j) for i in range(h) for j in range(i,h) if K[i]&K[j])
            loss=frozenset((i,b) for i,f in enumerate(F) for b in P.Bans if b&f)
            mismatch=frozenset((i,t,g) for i in range(h) for t,g in P.guards
                               if (F,K)[t][i]!=g&(v.endF,v.endK)[t])
            sig=(diff,collide,loss,mismatch)
            if parts: sig=tuple(a|b|c for a,b,c in zip(sig,parts[0][3],parts[1][3]))
            if P.clones:
                sig=(distinct,)+sig[1:]
            if v==P.root and len(sig[0])!=len(pairs): return
            cachekey=F,K,tuple(k[4] for k in parts)
            if cachekey not in cached:
                cached[cachekey]=tuple(raw(v,d,pos,tuple(k[4][d] for k in parts),mon) for d in (0,1))
            key=A,e&v.E,tuple(divide[j] for j in v.J),sig,cached[cachekey]
            front=pool[key]
            mon.pay(len(front))
            if any(all(x<=y for x,y in zip(z,prices)) for z in front): return
            for z in list(front):
                if all(x<=y for x,y in zip(prices,z)): del front[z]
            front[prices]=ptr
            mon.cap('front',len(front))
        groups=set(v.J)|set(v.test)
        if v.i is not None:
            L=P.menu[v.i]
            for idx in product(range(len(L)),repeat=h):
                mon.pay()
                if v.i==0 and list(idx)!=sorted(idx): continue
                p=tuple(L[j][0] for j in idx)
                offer([a[:3] for a in p],union(a[3] for a in p),{j:partition(idx) for j in groups},
                      tuple(L[j][1] for j in idx),idx,(),frozenset((i,j) for i,j in pairs if idx[i]!=idx[j]))
        else:
            for i,(a,c,_) in enumerate(v.A.db):
                A=dict(zip(v.A.J,a[2]))
                for j,(b,z,_) in enumerate(v.B.db):
                    mon.pay()
                    if any(x[0]&y[0] for x,y in zip(a[0],b[0])): continue
                    rows=[combine(x,y) for x,y in zip(a[0],b[0])]
                    B=dict(zip(v.B.J,b[2]))
                    D={g:partition(zip(A.get(g,(0,)*h),B.get(g,(0,)*h))) for g in groups}
                    offer(rows,a[1]|b[1],D,tuple(x+y for x,y in zip(c,z)),(i,j),(a,b),a[3][0]|b[3][0])
        v.db=[(k,c,p) for k,f in pool.items() for c,p in f.items()]
        mon.pay(len(v.db),'records')
    return [[list(ptr) for _,_,ptr in v.db] for v in P.nodes]

def recover(P,p,c,x):
    arch=[[None]*len(P.L) for _ in c]; effects=[(Z,Z,Z) for _ in c]
    def walk(v,p):
        if v.i is not None:
            L=P.menu[v.i]
            for j,t in enumerate(p):
                k,_,ids=L[t]; arch[j][v.i]=list(ids)
                effects[j]=tuple(s|r for s,r in zip(effects[j],k[1:]))
        else:
            for child,i in zip((v.A,v.B),p): walk(child,child.db[i][2])
    walk(P.root,p)
    return arch,[dict(fail=sorted(f),cool=sorted(k),tasks=sorted(e),cost=str(q),x=str(w))
                 for (f,k,e),q,w in zip(effects,c,x)]

