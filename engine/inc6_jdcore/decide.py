"""Strict LP feasibility by active faces."""
from fractions import Fraction as Q
from itertools import combinations

def unique_system(eq,n):
    basis={}
    for row,rhs in eq:
        r=list(map(Q,row))+[Q(rhs)]
        for j,a in basis.items():
            q=r[j]
            if q: r=[b-q*c for b,c in zip(r,a)]
        j=next((i for i in range(n) if r[i]),None)
        if j is None:
            if r[n]: return None
            continue
        r=[x/r[j] for x in r]
        for i,a in basis.items():
            q=a[j]
            if q: basis[i]=[b-q*c for b,c in zip(a,r)]
        basis[j]=r
    if len(basis)==n: return [basis[j][n] for j in range(n)]

def positive(audit,A,C):
    h=len(A); seen={}
    for col in audit:
        mask=tuple(int(col["ban"] not in f and k.isdisjoint(col["y"])) for _,f,k in A)
        m=min((v for v,b in zip(C,mask) if b),default=None)
        if (None if m is None else str(m))!=col["cost"]: return
        b=Q(col["mass"])
        if seen.setdefault(mask,b)!=b: return
    eq=[(m+(0,),w) for m,w in seen.items()]
    for size in range(1,h+1):
        for ids in combinations(range(h),size):
            x=unique_system(eq+[(tuple(int(j==i) for j in range(h))+(-1,),0) for i in ids],h+1)
            if x and x[-1]>0 and min(x[:-1])>=x[-1]: return x[:-1]

