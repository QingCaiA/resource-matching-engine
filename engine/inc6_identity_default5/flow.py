"""Integral successive shortest paths, with final reachability cut or residual potentials."""
from .syntax import need
from .model import network,digest
from time import perf_counter_ns as now

def optimize(net):
    t,k,E=net
    f=[0]*len(E)
    def relax(super_source=False):
        d=[0 if super_source or i==0 else None for i in range(t+1)]
        pred=[None]*(t+1)
        for _ in range(t+1):
            changed=False
            for i,(u,v,b,w) in enumerate(E):
                if f[i]<b and d[u] is not None and (d[v] is None or d[v]>d[u]+w):
                    d[v]=d[u]+w; pred[v]=(u,i,1); changed=True
                if f[i] and d[v] is not None and (d[u] is None or d[u]>d[v]-w):
                    d[u]=d[v]-w; pred[u]=(v,i,-1); changed=True
            if not changed: return d,pred
        raise ArithmeticError('negative residual cycle')
    for _ in range(k):
        d,b=relax()
        if d[t] is None:
            return None,dict(cut=[i for i,v in enumerate(d) if v is not None])
        v=t
        while v:
            v,i,m=b[v];f[i]+=m
    return f,None

def prove(net,f,cut):
    if cut is not None: return cut
    t,k,E=net
    p=[0]*(t+1)
    for _ in range(t+1):
        done=True
        for x,(u,v,b,w) in zip(f,E):
            if x<b and p[v]>p[u]+w: p[v]=p[u]+w;done=False
            if x and p[u]>p[v]-w: p[u]=p[v]-w;done=False
        if done: return dict(flow=[[i,x] for i,x in enumerate(f) if x],potential=p)
    raise ArithmeticError('inconsistent optimum')

class Bank:
    def __init__(self,C,ns):
        self.C=C; self.records={}; self.cache={}; self.ns=ns; self.edges=0
    def get(self,slots,e):
        C=self.C
        start=now()
        # Exact key in memory. Content fingerprints only index portable evidence.
        key=e,tuple(tuple(sorted(S.items())) for S in slots)
        cached=key in self.cache
        self.ns['cache']+=now()-start
        if cached:
            C.M.c['hits']+=1
            return self.cache[key]
        C.M.charge('networks')
        start=now()
        net=network(C,slots,e)
        self.edges+=len(net[2])
        f,cut=optimize(net)
        out=None
        if f is not None:
            t,k,E=net
            chosen={u:C.people[v-k-1] for (u,v,_,_),x in zip(E,f) if x and 1<=u<=len(slots)}
            out=sum(x*w for (_,_,_,w),x in zip(E,f)),[chosen[i+1] for i in range(len(slots))]
        self.ns['flow']+=now()-start
        start=now()
        name=digest(net)
        self.records[name]=prove(net,f,cut)
        self.ns['certificate']+=now()-start
        start=now()
        self.cache[key]=out
        self.ns['cache']+=now()-start
        return out

