"""Additive cost bound evaluated before constructing any ledger or slot table."""
from math import comb,prod,gcd
from functools import lru_cache
from fractions import Fraction as Q
from .compile_paths import scope_data,balanced
from .protocol import unit,select,Limit

def envelope(d,L,ceiling):
    n=len(L); allmask=(1<<n)-1
    T=len(d['rule']['layers']); U=unit(d)
    u,e,j=scope_data(d,L)
    mask=lambda I:sum(1<<i for i in I)
    names=[list(map(mask,z.values())) for z in (u,e)]
    effects=[{(a,x) for row in choices for a in (1,2) for x in row[a]} for choices in L]
    tags=set().union(*effects)
    h0=min(d['H'],1<<len(tags),prod(sum(v[0] for v in M.values()) for M in L))
    h=min(h0,ceiling)
    if h>16:raise Limit('planning arity')
    # A redundant constraint may still label a gate when H exceeds the padded arity.
    caps=[(mask(I),min(b,h)) for I,b in j if b<d['H']]
    H=max(h,1)
    @lru_cache(None)
    def stir(a,b):
        if not a or not b:return int(a==b)
        return stir(a-1,b-1)+b*stir(a-1,b)
    def words(i):
        l=len(L[i]); m=min([h,l]+[b for S,b in caps if S>>i&1])
        return sum(stir(h,k)*prod(range(l-k+1,l+1)) for k in range(1,m+1))
    def diff(values):
        v=values or [0]
        return max(v)-min(v),gcd(*(x-v[0] for x in v))
    dx=[diff([int(U*v[2]) for v in M.values()]) for M in L]
    fees=[diff([int(U*Q(a.get('fee',0))) for z in layer for a in z['edges']]) for layer in d['rule']['layers']]
    fee=gcd(*(g for _,g in fees))
    alphabet=list(map(len,L)); rows=list(map(words,range(n)))
    axes=H+comb(H+T-1,H-1)
    def pow_min(a,b,limit):
        if a<=1 or limit<=1:return min(a,limit)
        if b>=limit.bit_length():return limit
        return min(a**b,limit)
    @lru_cache(None)
    def cut(I):
        active=[i for i in range(n) if I>>i&1]
        cross=lambda S:bool(I&S and S&~I)
        x,y=(sum(map(cross,z)) for z in names)
        f=len(set().union(*(effects[i] for i in active)))
        eq=prod(sum(stir(h,k) for k in range(1,b+1)) for S,b in caps if cross(S))
        one=min(prod(alphabet[i] for i in active),1<<(x+y+f))
        raw=prod(rows[i] for i in active)
        gates=min(raw,eq<<(h*(x+f)+y))
        span=sum(dx[i][0] for i in active)
        step=gcd(*(dx[i][1] for i in active))
        outside=gcd(fee,*(v for i,(_,v) in enumerate(dx) if not I>>i&1))
        cuts=1 if not span else (1+(T*span+outside-1)//outside if outside else 2)
        width=min(raw,(1+span//(step or 1))**h,pow_min(cuts,axes,raw))
        return one,gates,min(raw,gates*width),width
    R=cut(allmask)[1]
    rounds=2+(T*sum(s for s,g in dx)+sum(s for s,g in fees)).bit_length()
    A=H+comb(H,2)+1
    def counts(I,a=0,b=0):
        if a:return [x*y for x,y in zip(cut(a),cut(b))][:3]
        i=I.bit_length()-1
        return [alphabet[i],rows[i],rows[i]]
    def charge(I,a=0,b=0):
        s,q,r=counts(I,a,b)
        return (s+q)*2+R*(q*A*A+(1+rounds)*r)
    tested=0
    @lru_cache(None)
    def opt(I):
        nonlocal tested
        if I&(I-1)==0:return charge(I),I.bit_length()-1
        a=I&(I-1);best=None
        while a:
            b=I^a
            if a<b:
                tested+=1
                x,p=opt(a);y,q=opt(b)
                v=charge(I,a,b)+x+y
                if best is None or v<best[0]:best=v,[p,q]
            a=I&(a-1)
        return best
    report=[]
    def inspect(tree,save=False):
        if type(tree)==int:I=1<<tree;a=b=x=y=0
        else:
            a,x=inspect(tree[0],save);b,y=inspect(tree[1],save);I=a|b
        if save:report.append(counts(I,a,b)+list(cut(I)))
        return I,x+y+charge(I,a,b)
    current=select(d,'auto')[0]
    def chain(order):
        t=order[0]
        for i in order[1:]:t=[t,i]
        return t
    if n<=8:
        val,t=opt(allmask); method='all'
    else:
        idx=list(range(n))
        grids=sorted(idx,key=lambda i:(dx[i][1],dx[i][0],i))
        choices=[current,balanced(idx),chain(idx),chain(grids),balanced(grids)]
        tested=len(choices)
        def measure(z):
            report.clear()
            val=inspect(z,True)[1]
            structure=sum(a+b for a,b,*_ in report)
            report.clear()
            def depth(t):return 0 if type(t)==int else 1+max(map(depth,t))
            return (depth(z),structure,val) if T==1 and h<=3 else (0,0,val)
        (depth,structure,val),i=min((measure(z),i) for i,z in enumerate(choices))
        t=choices[i];method='menu-'+str(i)
    inspect(t,True)
    mode='pair' if (T==1 and h<=3) or (T<=3 and not any(x for x,g in dx) and h<=3) else 'dag'
    return t,mode,dict(selector=method,tree=t,splits=tested,profiles=cut.cache_info().currsize,
          upper_arity=h0,admitted_arity=h,alphabet=alphabet,leaf_words=rows,axes=axes,rounds=rounds,
          estimate=val,given_or_default=inspect(current)[1],root_bound=R,
          layout=['ledger_trials','joins','rank_trials','ledger','gates','priced','width'],cuts=report)
