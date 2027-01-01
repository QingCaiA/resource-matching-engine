"""TREE6. Read-only local menus -> one finite DEFAULT5 binary plan.

No ledgers, global gate construction, price trials or solver calls here.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, comb, prod, lcm
from core5.compile_paths import scope_data, balanced
from core5.protocol import unit, select, Limit, DEFAULT


def affine(d,L,fx,h):
    """Solve only differences within each private signal class."""
    locked={i for group,b in d.get('limits',[]) if b==1 for i in group}
    freq=Counter(x for s in fx for x in s)
    must=set(d.get('must',()))
    basis={}
    info=dict(locked=sorted(locked),columns=len(must),equations=0,rank=0,updates=0)
    def finish(success,why,alpha=None):
        info.update(certified=success,reason=why,rank=len(basis),
                    potentials={x:str(v) for x,v in (alpha or {}).items() if v})
        return info
    if h<=1:return finish(True,'one slot')
    for i,M in enumerate(L):
        if i in locked:continue
        prev={}
        for (u,f,k,_),(_,_,c,_) in M.items():
            sig=frozenset((a,z) for a,S in ((1,f),(2,k)) for z in S if freq[a,z]==1)
            U=u&must
            if sig not in prev:prev[sig]=U,c;continue
            V,y=prev[sig]
            b=Q(c-y);info['equations']+=1
            if U==V and not b:continue
            row={x:Q(1 if x in U else -1) for x in U^V}
            while row:
                x=min(row);p=row[x]
                if x not in basis:
                    basis[x]={k:v/p for k,v in row.items()},b/p
                    break
                r,t=basis[x]
                info['updates']+=len(r)
                if info['updates']>200000:return finish(False,'linear work cap')
                b-=p*t
                for j,v in r.items():
                    row[j]=row.get(j,0)-v*p
                    if not row[j]:del row[j]
            else:
                if b:return finish(False,'inconsistent differences')
    sol={}
    for x in sorted(basis,reverse=True):
        row,b=basis[x]
        sol[x]=b-sum(v*sol.get(y,0) for y,v in row.items() if y!=x)
    return finish(True,'private signals + mandatory potentials',sol)


def envelope(d,L,ceiling,*,limits=None,policy=None):
    n=len(L); goal=(1<<n)-1; layers=d['rule']['layers']; T=len(layers); U=unit(d)
    u,e,j=scope_data(d,L)
    mask=lambda I:sum(1<<i for i in I)
    names=[list(map(mask,z.values())) for z in (u,e)]
    fx=[{(a,x) for row in choices for a in (1,2) for x in row[a]} for choices in L]
    h0=min(d['H'],1<<len(set().union(*fx)),prod(sum(v[0] for v in M.values()) for M in L))
    h=min(h0,ceiling)
    if h>16:raise Limit('planning arity')
    cert=affine(d,L,fx,h)
    line=cert['certified']
    mode='pair' if line else 'dag'
    caps=[(mask(I),min(b,h)) for I,b in j if b<d['H']]
    @lru_cache(None)
    def stir(a,b):
        if not a or not b:return int(a==b)
        return stir(a-1,b-1)+b*stir(a-1,b)
    def words(i,l):
        m=min([h,l]+[b for S,b in caps if S>>i&1])
        return sum(stir(h,k)*prod(range(l-k+1,l+1)) for k in range(1,m+1))
    def diff(values):
        v=values or [0]
        return max(v)-min(v),gcd(*(x-v[0] for x in v))
    dx=[diff([int(U*v[2]) for v in M.values()]) for M in L]
    fees=[diff([int(U*Q(a.get('fee',0))) for z in layer for a in z['edges']]) for layer in layers]
    fee=gcd(*(g for _,g in fees))
    alphabet=list(map(len,L)); rows=[words(i,a) for i,a in enumerate(alphabet)]
    prices=[words(i,len({v[2] for v in M.values()})) for i,M in enumerate(L)]
    axes=h+comb(h+T-1,h-1) if h else 0
    def pow_min(a,b,limit):
        if a<=1 or limit<=1:return min(a,limit)
        if b>=limit.bit_length():return limit
        return min(a**b,limit)
    @lru_cache(None)
    def cut(I):
        active=[i for i in range(n) if I>>i&1]
        cross=lambda S:bool(I&S and S&~I)
        x,y=(sum(map(cross,z)) for z in names)
        f=len(set().union(*(fx[i] for i in active)))
        eq=prod(sum(stir(h,k) for k in range(1,b+1)) for S,b in caps if cross(S))
        one=min(prod(alphabet[i] for i in active),1<<(x+y+f))
        raw=prod(rows[i] for i in active)
        gates=min(raw,eq<<(h*(x+f)+y))
        if line:return one,gates,gates,int(gates>0)
        span=sum(dx[i][0] for i in active)
        step=gcd(*(dx[i][1] for i in active))
        outside=gcd(fee,*(v for i,(_,v) in enumerate(dx) if not I>>i&1))
        cuts=1 if not span else (1+(T*span+outside-1)//outside if outside else 2)
        width=min(prod(prices[i] for i in active),pow_min(1+span//(step or 1),h,raw),pow_min(cuts,axes,raw))
        return one,gates,min(raw,gates*width),width
    S,G,_,_=cut(goal)
    R=min(G,sum(comb(S,k) for k in range(1,h+1)))
    rounds=1 if line else 2+(T*sum(s for s,g in dx)+sum(s for s,g in fees)).bit_length()
    keys=['states','joins','trials','width']
    B=[max(1,(limits or {}).get(k,DEFAULT[k])) for k in keys]
    scale=lcm(*B)
    ws,wq,wr,ww=[scale//b for b in B]
    def counts(I,a=0,b=0):
        if a:return [x*y for x,y in zip(cut(a)[:3],cut(b)[:3])]
        i=I.bit_length()-1
        return [alphabet[i],rows[i],rows[i]]
    def charge(I,a=0,b=0):
        s,q,r=counts(I,a,b)
        return ws*s+wq*q+wr*R*rounds*r
    def inspect(t,report=None):
        if type(t)==int:I=1<<t;a=b=x=y=w=v=0
        else:
            a,x,w=inspect(t[0],report);b,y,v=inspect(t[1],report);I=a|b
        if report is not None:report.append(counts(I,a,b)+list(cut(I)))
        return I,x+y+charge(I,a,b),max(w,v,cut(I)[3] if R else 0)
    current=select(d,'auto')[0]
    tested=0;passes=0
    def chain(order):
        t=order[0]
        for i in order[1:]:t=[t,i]
        return t
    if n<=8:
        domain='all'; levels=sorted({cut(I)[3] if R else 0 for I in range(1,goal+1)})
        @lru_cache(None)
        def fixed(k):
            nonlocal tested,passes
            passes+=1
            dp={}
            for I in range(1,goal+1):
                if R and cut(I)[3]>levels[k]:continue
                if not I&(I-1):
                    dp[I]=charge(I),I.bit_length()-1;continue
                a=I&(I-1)
                while a:
                    b=I^a
                    if a<b:
                        tested+=1
                        if a in dp and b in dp:
                            x,p=dp[a];y,q=dp[b]
                            score=x+y+charge(I,a,b)
                            if I not in dp or score<dp[I][0]:dp[I]=score,[p,q]
                    a=I&(a-1)
            return dp.get(goal)
        lo,hi=0,len(levels)
        while lo<hi:
            k=(lo+hi)//2
            best=fixed(k)
            if best is not None and best[0]<=ww*levels[k]:hi=k
            else:lo=k+1
        candidates=[fixed(k)[1] for k in (lo-1,lo) if 0<=k<len(levels) and fixed(k)]
    else:
        domain='menu'; idx=list(range(n)); grid=sorted(idx,key=lambda i:(dx[i][1],dx[i][0],i))
        twos=sorted(idx,key=lambda i:(dx[i][1]&-dx[i][1],dx[i],i))
        candidates=[current,balanced(idx),chain(idx),chain(grid),balanced(grid),chain(twos),balanced(twos)]
        tested=len(candidates)*(n-1);passes=1
    def key(t):
        _,v,w=inspect(t)
        return max(v,w*ww),v,w
    t=min(candidates,key=key)
    prior=key(t)[0]
    # A different domain for price-stressed single-day paths. Keep one
    # connected prefix; choose between its two orientations before building.
    if n>8 and T==1 and not line and h<=4:
        edges={i:set() for i in range(n)}
        if all(len(S)<=2 for S in u.values()):
            for S in u.values():
                if len(S)==2:
                    i,jj=sorted(S);edges[i].add(jj);edges[jj].add(i)
            ends=[i for i,S in edges.items() if len(S)==1]
            if len(ends)==2 and max(map(len,edges.values()))<=2:
                order=[ends[0]];visited=set(order)
                while edges[order[-1]]-visited:
                    nxt=min(edges[order[-1]]-visited);order.append(nxt);visited.add(nxt)
                rest=[i for i in range(n) if not edges[i]]
                if len(order)+len(rest)==n:
                    t=min((chain(order+rest),chain(order[::-1]+rest)),key=key)
                    tested+=2*(n-1);domain='connected-prefix'
    report=[];_,v,w=inspect(t,report)
    s,q,r=map(sum,zip(*(row[:3] for row in report)))
    totals=dict(zip(keys,[s,q,R*rounds*r,w]))
    val=2*(s+q)+R*(rounds+1)*r
    return t,mode,dict(selector='TREE6-'+domain,tree=t,splits=tested,passes=passes,profiles=cut.cache_info().currsize,
          upper_arity=h0,admitted_arity=h,alphabet=alphabet,leaf_words=rows,axes=axes,rounds=rounds,
          estimate=val,given_or_default=key(current)[0],root_bound=R,affine=cert,prior_score=prior,
          resource_model=dict(ceilings=B,upper=totals,scale=scale,score=max(v,w*ww),sum_score=v,
                              screening=[k for k,z in totals.items() if z>(limits or {}).get(k,DEFAULT[k])]),
          layout=['ledger_trials','joins','rank_trials','ledger','gates','priced','width'],cuts=report)

