"""Small h, exact counts of structural products, before legality and prices."""
from math import comb,perm,prod
from functools import lru_cache
from collections import Counter
from itertools import chain
CUT=10**24
def sat(x):return min(CUT,x)
def power(n,k):
    if k==0:return 1
    if n<=1:return n
    return sat(n**min(k,80))
@lru_cache(maxsize=7)
def parts(h):
    if h==0:return ((),)
    return tuple(p+(x,) for p in parts(h-1) for x in range(2+max(p,default=-1)))
def meet(x,y):
    numbers={}
    return tuple(numbers.setdefault(z,len(numbers)) for z in zip(x,y))
class StopShape(Exception):pass
def count(t,L,h,anchor,G,pay):
    # Include the global distinctness requirement even if the port ignores row IDs.
    groups=[(set(I),b) for I,b in G if b<h]+[(set(range(len(L))),None)]
    totals=Counter()
    def walk(node):
        if type(node)==int:
            inside={node}
            def trial():
                for p in parts(h):
                    pay(1)
                    k=1+max(p);n=L[node]
                    if n<k:continue
                    if node==anchor:
                        if p!=tuple(sorted(p)):continue
                        m=comb(n,k)
                    else:m=perm(n,k)
                    yield {j:p for j,(A,_) in enumerate(groups) if node in A},m
        else:
            i,a=walk(node[0]);j,b=walk(node[1]);inside=i|j
            def trial():
                for left,x in a.items():
                    for right,y in b.items():
                        pay(1)
                        d=dict(left)
                        for k,v in right:d[k]=meet(d[k],v) if k in d else v
                        yield d,x*y
        out=Counter()
        for d,m in trial():
            pay(len(d))
            if type(node)!=int:totals['joins']=sat(totals['joins']+m)
            for k,p in list(d.items()):
                A,bound=groups[k]
                if A<=inside:
                    blocks=max(p)+1
                    if (blocks<h if bound is None else blocks>bound):break
                    del d[k]
            else:
                z=tuple(sorted(d.items()))
                out[z]=sat(out[z]+m)
                totals['records']=sat(totals['records']+m)
        return inside,out
    _,r=walk(t)
    return dict(h=h,root=r[()],records=totals['records'],joins=totals['joins'])

def structural(t,menus,a,G,pay):
    n=0
    def debit(k):
        nonlocal n
        n+=k
        if n>40000:raise StopShape
    rows=[]
    try:
        for h,L in enumerate(menus,1):
            if len(G)>64:raise StopShape
            rows.append(count(t,L,h,a,G,debit))
    except StopShape:pass
    pay(n)
    return dict(levels=rows,complete=len(rows)==len(menus),charged=n)

def game(rule,P,h):
    if P is None:return None
    # Safe envelope for synthesis.Game.first, per invocation (not for cyclic replay).
    states=len(rule['initial']);F=1;work=belief=0;phases=[]
    read=prod(P.sizes[i] for i in P.read)
    for t,L in enumerate(rule['layers']):
        last=t+1==len(rule['layers']);obs=len({v['obs'] for v in L})
        width=min(states,obs*read)
        actions=power(h,width)
        writes=1
        for i,w in enumerate(P.write):
            if not w or last:continue
            regs,see,idx=w
            keys=prod(P.sizes[l] for l in regs)*(obs if see else 1)*(h if idx else 1)
            writes=sat(writes*power(P.sizes[i],min(keys,states,obs*P.K)))
        offered=sat(F*actions*writes)
        # A single scalar remains on the last layer.
        compare=offered if last else sat(offered*(offered-1)//2)
        work=sat(work+F*actions+offered*states+compare)
        F=min(1,offered) if last else offered
        belief=sat(belief+F)
        phases.append([states,width,actions,writes,F])
        if not last:
            states=min(states*max(len(s['edges']) for s in L),len(rule['layers'][t+1])*h*P.K)
    return dict(h=h,work=work,belief=belief,phases=phases)
