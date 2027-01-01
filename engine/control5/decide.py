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

def game(rule,A,C):
    L=rule["layers"]; T=len(L)
    @lru_cache(None)
    def dp(t,y,belief):
        if t==T: return max(v for i,v in belief),None
        parts=defaultdict(list)
        for i,w in belief: parts[L[t][i]["obs"]].append((i,w))
        worst=None; branches={}
        for obs,events in sorted(parts.items()):
            best=None
            for j,(_,f,k) in enumerate(A):
                if y&k: continue
                nxt={}
                for i,w in events:
                    s=L[t][i]
                    if s["ban"] in f: break
                    eligible=False
                    for e in s["edges"]:
                        if ("fail" in e and set(e["fail"])!=f) or ("cool" in e and set(e["cool"])!=k): continue
                        eligible=True
                        u=e["to"]; cost=w+Q(e.get("fee",0))
                        nxt[u]=max(nxt.get(u,cost),cost)
                    if not eligible: break
                else:
                    z=max(nxt.values())
                    value,sub=dp(t+1,k,tuple(sorted((i,w-z) for i,w in nxt.items())))
                    if value is not None and (best is None or value+z+C[j]<best):
                        best=value+z+C[j]; branches[obs]=(j,sub)
            if best is None: return None,None
            worst=best if worst is None else max(worst,best)
        return worst,branches
    cost,tree=dp(0,frozenset(),tuple(sorted((i,Q(0)) for i in rule["initial"])))
    if cost is None: return None,None
    nodes=[]
    def emit(b):
        if b is None: return -1
        i=len(nodes); nodes.append({})
        for obs,(j,q) in b.items(): nodes[i][obs]=[j,emit(q)]
        return i
    emit(tree)
    return cost,dict(nodes=nodes,days=T)

