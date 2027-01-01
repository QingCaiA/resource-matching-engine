from fractions import Fraction as Q
from .uc_contract import num

def gives_positive(rows,columns):
    # Independent enumeration of basic supports of the nonnegative polytope.
    eq={}
    mask=(1<<len(rows))-1
    for a in columns:
        active=[i for i,(f,k,c) in enumerate(rows) if a["ban"] not in f and k.isdisjoint(a["y"])]
        # One-sided: even fictitiously cheap lower prices must not be discarded.
        if active:
            if a["cost"] is None or min(rows[i][2] for i in active)>num(a["cost"]): return False
        elif a["cost"] is not None: return False
        key=sum(1<<i for i in active)
        if eq.setdefault(key,num(a["mass"]))!=num(a["mass"]): return False
    covered=0
    for support in range(1,mask+1):
        if support&~covered==0: continue
        ids=[i for i in range(len(rows)) if support>>i&1]
        M=[[Q(int(m>>i&1)) for i in ids]+[b] for m,b in eq.items()]
        for j in range(len(ids)):
            k=next((i for i in range(j,len(M)) if M[i][j]),None)
            if k is None: break
            M[j],M[k]=M[k],M[j]
            M[j]=[v/M[j][j] for v in M[j]]
            for i,u in enumerate(M):
                if i!=j and u[j]:
                    M[i]=[x-u[j]*y for x,y in zip(u,M[j])]
        else:
            if all(r[-1]>0 for r in M[:len(ids)]) and all(not r[-1] for r in M[len(ids):]):
                covered|=support
                if covered==mask: return True
    return False

