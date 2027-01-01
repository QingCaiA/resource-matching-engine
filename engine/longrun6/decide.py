"""Strict LP feasibility by active faces. Max-plus public belief strategy."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations
from functools import lru_cache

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

