"""Input-only layout selection. No solved costs or certificates."""
from .compile_paths import scope_data,balanced
from .protocol import select
from math import prod
from functools import lru_cache

def flatten(t):
    return [t] if type(t)==int else flatten(t[0])+flatten(t[1])

def splits(I):
    a=(I-1)&I
    while a:
        if a&(I&-I):yield a,I^a
        a=(a-1)&I

def plan(d,L,workload,mode='auto',layout='auto'):
    c,w=workload
    n=len(L);allset=(1<<n)-1
    U,E,J=scope_data(d,L)
    labels=[{(j,t) for k in M for j in (1,2) for t in k[j]} for M in L]
    h=min(9,d['H'],1<<len(set().union(*labels)))
    masks=lambda dic:[sum(1<<i for i in S) for S in dic]
    u,e,g=masks(U.values()),masks(E.values()),masks(S for S,b in J if b<d['H'])
    mult=[len(row) for row in L]
    single={next(iter(A)) for A,b in J if len(A)==1 and b==1 and b<d['H']}
    tagged=any(len({v[2] for v in row.values()})>1 for row in L)
    guess='mod' if len(d['rule']['layers'])==1 and h<=4 and tagged else 'dag'
    if mode!='auto':guess=mode
    fan=3 if guess=='mod' else 1 if guess=='pair' else 1+min(7,len(d['rule']['layers'])+1)
    @lru_cache(None)
    def profile(I):
        def cross(M):return sum(bool(x&I and x&~I) for x in M)
        ids=[i for i in range(n) if I>>i&1]
        b=cross(u)+len(set().union(*(labels[i] for i in ids)))
        t=cross(e);j=cross(g)
        raw=prod(mult[i] for i in ids)
        one=min(raw,1<<(b+t))
        tuples=prod(mult[i]**(1 if i in single else h) for i in ids)
        slots=min(tuples,(1<<(b*h+t))*max(h,1)**(h*j)) if h else 0
        colors=min(fan,prod(len({v[2] for v in L[i].values()}) for i in ids))
        return one,slots,colors
    def local(I,a=0,b=0):
        if a:
            x,y,z=profile(a);r,s,t=profile(b)
            one,joins,rank=x*r,y*s,y*s*z*t
        else:
            i=I.bit_length()-1
            one=mult[i];joins=one**(1 if i in single else h) if h else 0
            rank=joins
        return (1+c)*(one+joins+rank)+w*(rank if guess=='dag' else 0)
    stats={'tested':0}
    @lru_cache(None)
    def opt(I):
        if not I&(I-1):return local(I),I.bit_length()-1
        best=None
        for a,b in splits(I):
            l,t=opt(a);r,v=opt(b)
            stats['tested']+=1
            z=l+r+local(I,a,b)
            if best is None or z<best[0]:best=z,[t,v]
        return best
    def score(t):
        if type(t)==int:return 1<<t,local(1<<t)
        a,l=score(t[0]);b,r=score(t[1])
        return a|b,l+r+local(a|b,a,b)
    raw=select(d,'auto')[0]
    signatures=[sorted(v[2] for v in M.values()) for M in L]
    if (layout=='auto' and guess in ('mod','pair') and n>=4 and not n%2
            and signatures[:n//2]==signatures[n//2:]):
        t=balanced(list(range(n)));z=score(t)[1];rule='matched halves';stats['tested']=1
    elif layout=='auto' and n<=8:
        z,t=opt(allset);rule='subset'
    else:
        seq=list(range(n))
        def chain(p):
            v=p[0]
            for i in p[1:]:v=[v,i]
            return v
        menu=[raw]
        if layout=='balanced':menu=[balanced(seq)]
        if layout=='left':menu=[chain(seq)]
        if layout=='auto':
            if guess!='dag' or n<=18:menu.extend([balanced(seq),chain(seq)])
            if n<=18:
                byprice=sorted(seq,key=lambda i:max((v[2] for v in L[i].values()),default=0))
                menu.extend([balanced(byprice),chain(byprice)])
        z,j=min((score(t)[1],j) for j,t in enumerate(menu))
        t=menu[j];stats['tested']=len(menu);rule='menu'
    return dict(method=guess,tree=t,order=flatten(t),proxy=z,domain=rule,
                profiles=profile.cache_info().currsize,**stats)
