"""Binary symbolic quotient with sibling-sensitive residuals. No Pareto routine."""
from .hidden import AP,point,dot,rank2,compile_tests,hits
from .uc_contract import need
from itertools import product,combinations
from math import gcd,prod
from functools import lru_cache

def plus(x,y):return AP(x.lo+y.lo,x.hi+y.hi,gcd(x.gap,y.gap))
def sums(a,b):return tuple(x+y for x,y in zip(a,b))

class Slice:
    def __init__(self,P,u,k,U):
        self.m=P.meter;self.k=k;self.root=u
        self.minimum=lru_cache(None)(self.minimum)
        active={u};self.edges={}
        for i in range(u,-1,-1):
            if i in active:
                choices=self.edges[i]=[]
                for t in P.gates[i]:
                    if t[0]=='P':
                        active.update(t[1:]);choices.append(t)
                    else:
                        choices.append((*t[:3],tuple(int(p*U) for p in t[3][:k])))
        self.seq=sorted(active)
        self.m('slice_gates',len(active))
    def expand(self,i,groups):
        for t in self.edges[i]:
            if t[0]=='L':
                self.m('trials')
                yield (t[3],t)
            else:
                for a,b in product(groups[t[1]],groups[t[2]]):
                    self.m('trials')
                    yield (sums(a[0],b[0]),t,a,b)
    def minimum(self,i,f):
        self.m('steps')
        return min(dot(t[3],f) if t[0]=='L' else self.minimum(t[1],f)+self.minimum(t[2],f)
                   for t in self.edges[i])
    def anchors(self,game,valid,cap):
        k=self.k
        # Each linear form has one jointly realized minimizer. max is only a heuristic.
        axes=[(j,) for j in range(k)]+list(combinations(range(k),2))
        groups={}
        for i in self.seq:
            goals={}
            for ptr in self.expand(i,groups):
                c=ptr[0]
                for J in axes+[()]:
                    v=sum(c[j] for j in J) if J else max(c)
                    if J not in goals or v<goals[J][0]:goals[J]=(v,ptr)
            groups[i]=list({p[0]:p for v,p in goals.values()}.values())
            self.m.peak('anchors',len(groups[i]))
        best=None
        for p in groups[self.root]:
            if valid(p[0]):
                v=game.eval(p[0])
                if (cap is None or v<=cap) and (not best or v<best[0]):best=(v,p)
        return best

class Transfer:
    def __init__(self,G,game,tests,U):
        self.G=G;self.game=game
        fix,fl,win=compile_tests(game,tests,U)
        self.axes=[(f,point(0),b.lo) for f,b in fix.items()]+[(f,b,None) for f,b in sorted(game.allforms.items())]
        ins={};out={};bound={};self.valid=lambda c:all(any(c[j]==fl[j] for j in J) for J in win.values())
        # Keep one request's external choices separate. A parent context and a
        # sibling never both contain this request. Other axes share this split.
        pivot=next((G.edges[i][0][1] for i in reversed(G.seq)
                    if G.edges[i][0][0]=='L' and len(G.edges[i])>1),None)
        if pivot is not None:G.m('split_roots')
        packets={}
        def merge(dst,tag,arr):
            if tag in dst:arr=[x.hull(y) for x,y in zip(dst[tag],arr)]
            dst[tag]=arr
        def cross(dst,X,Y):
            for r,B in X.items():
                for s,C in Y.items():
                    need(r is None or s is None,'overlapping subtrees')
                    merge(dst,r if r is not None else s,[plus(x,y) for x,y in zip(B,C)])
        for i in G.seq:
            groups=packets[i]={}
            for t in G.edges[i]:
                if t[0]=='L':
                    tag=t[2] if t[1]==pivot else None
                    merge(groups,tag,[point(dot(f,t[3])) for f,a,b in self.axes])
                else:cross(groups,packets[t[1]],packets[t[2]])
            total={}
            for val in groups.values():merge(total,None,val)
            ins[i]=total[None]
        out[G.root]={None:[point(0)]*len(self.axes)}
        for i in reversed(G.seq):
            for t in G.edges[i]:
                if t[0]=='L':continue
                for u,v in (t[1:],t[:0:-1]):
                    cross(out.setdefault(u,{}),out[i],packets[v])
        for i in G.seq:
            bound[i]=sum(1 if t[0]=='L' else bound[t[1]]*bound[t[2]] for t in G.edges[i])
            w=1
            G.m.peak('outside_packets',len(out[i]))
            for j,((f,A,b),S) in enumerate(zip(self.axes,ins[i])):
                width=S.hi-S.lo;cuts=0
                for arr in out[i].values():
                    D=arr[j]
                    cuts+=min(A.size()*hits(D,width),D.size()*hits(A,width),hits(plus(A,D),width))
                w*=min(S.size(),1+cuts)
            bound[i]=min(bound[i],w)
        self.pre_bound=bound
        G.m.peak('width_bound',max(bound.values()))
        self.ins=ins;self.out=out
    def probe(self,B):
        G=self.G
        G.m('probes')
        pools={};maps=[]
        for i in G.seq:
            tests=[]
            for arr in self.out[i].values():
                for (f,A,b),D,S in zip(self.axes,arr,self.ins[i]):
                    if S.lo==S.hi:continue
                    z=B if b is None else b
                    if rank2(A,D,z-S.lo)!=rank2(A,D,z-S.hi):tests.append((f,A,D,z))
            by={};pool=pools[i]=[];image=[]
            for p in G.expand(i,pools):
                key=tuple(rank2(A,D,z-dot(f,p[0])) for f,A,D,z in tests)
                if key not in by:
                    by[key]=len(pool);pool.append(p)
                    G.m.peak('width',len(pool))
                image.append(by[key])
            need(len(pool)<=self.pre_bound[i],'class bound exceeded')
            maps.append(image)
        best=None
        for p in pools[G.root]:
            if self.valid(p[0]):
                v=self.game.eval(p[0])
                if v<=B and (not best or v<best[0]):best=(v,p)
        if best:return best,None
        return None,(maps,len(pools[G.root]))
    def lower_bills(self,maps):
        # The counterplay can visit moves omitted by the winning game.
        # Use the minimum of its precise count direction over a whole color.
        @lru_cache(None)
        def scan(f):
            bills={}
            for i,image in zip(self.G.seq,maps):
                best=[]
                def totals():
                    for t in self.G.edges[i]:
                        if t[0]=='L':yield dot(f,t[3])
                        else:
                            for a in bills[t[1]]:
                                for b in bills[t[2]]:yield a+b
                for z,v in zip(image,totals(),strict=True):
                    self.G.m('bill_terms')
                    if z==len(best):best.append(v)
                    else:best[z]=min(v,best[z])
                bills[i]=best
            return bills[self.G.root]
        return scan
    def search(self,cap):
        # The last failed test doubles as the exclusion certificate.
        costs=self.ins[self.G.root][:self.G.k]
        lo=self.game.eval([x.lo for x in costs])
        hi=self.game.eval([x.hi for x in costs])
        sol,negative=self.probe(hi if cap is None else min(cap,hi))
        if sol is None:return None,negative
        while lo<sol[0]:
            t=(lo+sol[0])//2
            opt,neg=self.probe(t)
            if opt is None:lo=t+1;negative=neg
            else:sol=opt
        if negative is None:
            # At the coordinate lower bound, even one color suffices.
            return sol,None
        return sol,negative
