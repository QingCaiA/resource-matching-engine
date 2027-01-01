"""Independent verifier. Reconstruct representatives from cover pointers.
No import of hz_local or hz_play. Use a fixed-ban join and direct raw slot tests.
"""
from .hz_common import *
from itertools import product
from collections import Counter
from .raw_audit import reverse_leaves,_pins,_bisect,_fits,_restore,_execution
from functools import lru_cache

def supports(eqs,h):
    covered=set()
    for k in range(1,h+1):
        for cols in combinations(range(h),k):
            if covered.issuperset(cols): continue
            M=[[Q(m>>i&1) for i in cols]+[b] for m,b in eqs.items()]
            for j in range(k):
                z=next((n for n in range(j,len(M)) if M[n][j]),None)
                if z is None: break
                M[j],M[z]=M[z],M[j]
                M[j]=[t/M[j][j] for t in M[j]]
                for n,row in enumerate(M):
                    if n!=j: M[n]=[a-row[j]*b for a,b in zip(row,M[j])]
            else:
                if all(row[-1]>0 for row in M[:k]) and all(not r[-1] for r in M[k:]):
                    covered.update(cols)
                    if len(covered)==h: return True
    return False

class Cut:
    def __init__(self,P,t):
        self.P=P; self.cache={}; self.fits={}
        if type(t) is int:
            self.I={t}; self.ix=t; self.children=[]
            self.L=sorted(P.L[t],key=ordkey)
        else:
            self.children=[Cut(P,x) for x in t]
            self.I=set.union(*(v.I for v in self.children))
        self.id=len(P.nodes); P.nodes.append(self)
        self.done=[]; self.edges=[]
        for sites in P.sites:
            self.done.append(frozenset(x for x,s in sites.items() if s<=self.I))
            self.edges.append(frozenset(x for x,s in sites.items() if s&self.I and s-self.I))
        self.new=[s-Z.union(*(w.done[j] for w in self.children)) for j,s in enumerate(self.done)]
        self.required=set(P.d.get('must',()))&self.new[0]
        self.bud=[(set(I),b) for I,b in P.d.get('limits',()) if set(I)&self.I and b<P.d['H']]
    def seats(self,e):
        if e not in self.fits: self.fits[e]=_fits(self.P.d,e)
        return self.fits[e]
    def group(self,row):
        if self.required<=row[0] and self.seats(row[3]&self.new[3]):
            return tuple(a&b for a,b in zip(row,self.edges))
    def scan(self,b,K,r):
        # b is fixed throughout the entire subtree. K is a list of fixed slot
        # cooldowns already internal at the cut under review. Apply those at leaves.
        K=tuple(k&self.P.occ[self.id] for k in K)
        key=(b if b in self.done[1]|self.edges[1] else None,K,r)
        if key in self.cache: return self.cache[key]
        tab={}; pay=self.P.mon.pay
        def add(y,R,m,n,c):
            if y is not None:
                if any(y[2]&z[2]&self.new[2] for z in R): return
                y=self.group(y)
                if y is None: return
                y=(y[0],Z,y[2],y[3])
            A=tuple(self.group(z) for z in R)
            if None in A: return
            code=(y,A,m)
            if code in tab:
                a,d=tab[code]; n+=a; c=min(c,d)
            tab[code]=(n,c)
        if not self.children:
            L=self.P.L[self.ix]
            allow=[x for x in L if b not in x[1]]
            for R in product(allow,repeat=r):
                w=Q(1)
                for v in R: w*=L[v][1]
                for y in [None,*L]:
                    pay()
                    cool=y[2] if y else Z
                    m=sum(1<<i for i,v in enumerate(K) if v.isdisjoint(cool))
                    add(y,R,m,w*(L[y][0] if y else 1),L[R[0]][2] if r==1 else 0)
        else:
            A,B=[v.scan(b,K,r) for v in self.children]
            for (x,S,i),(a,c) in A.items():
                for (y,T,j),(d,e) in B.items():
                    pay()
                    if (x is None)!=(y is None): continue
                    if x and x[0]&y[0] or any(l[0]&z[0] for l,z in zip(S,T)): continue
                    old=tuple(map(frozenset.union,x,y)) if x else None
                    R=[tuple(map(frozenset.union,l,z)) for l,z in zip(S,T)]
                    add(old,R,i&j,a*d,c+e)
        self.cache[key]=tab
        return tab
    def moments(self,F,K):
        qty=defaultdict(int); bill={}; price={}
        for b in [None,*self.done[1]]:
            ok=sum(1<<j for j,f in enumerate(F) if b not in f)
            for (y,_,m),(n,_) in self.scan(b,K,0).items(): qty[y,b is None,m&ok]+=n
            for (y,(u,),m),(w,p) in self.scan(b,K,1).items():
                k=y,u,b is None,m&ok
                bill[k]=bill.get(k,0)+w; price[k]=min(p,price.get(k,p))
        return tuple(frozenset(d.items()) for d in (qty,bill,price))
    def make(self,ref,h):
        self.P.mon.pay()
        if self.children:
            a,b=[v.accepted[i] for v,i in zip(self.children,ref)]
            if any(x[0]&y[0] for x,y in zip(a[0],b[0])): return
            R=[tuple(map(frozenset.union,x,y)) for x,y in zip(a[0],b[0])]
            D=a[1]|b[1]
            C=tuple(x+y for x,y in zip(a[2],b[2]))
        else:
            if self.ix==0 and list(ref)!=sorted(ref): return
            R=[self.L[i][0] for i in ref]; D={self.ix:ref}
            C=tuple(self.L[j][1] for j in ref)
        E=Z.union(*(x[3] for x in R))
        if any(not self.required<=x[0] for x in R) or not self.seats(E&self.new[3]): return
        projections=[]
        for S,t in self.bud:
            q=list(zip(*(D[i] for i in sorted(S&self.I))))
            if not S-self.I:
                if len(set(q))>t: return
            else: projections.append(tuple(q.index(x) for x in q))
        F=tuple(x[1]&self.done[1] for x in R); K=tuple(x[2]&self.done[2] for x in R)
        z=list(zip(F,K))
        if self.P.clones: z=list(zip(*(D[i] for i in sorted(D))))
        if self is self.P.root and len(set(z))<h: return
        ident=tuple(z.index(x) for x in z)
        block=tuple(bool(v&w) for v in K for w in K)
        used=tuple(frozenset(g for g in self.P.bans if g&x) for x in F)
        matches=tuple(frozenset((u,g) for u,g in self.P.guards if x[u]==g&self.done[u+1]) for x in zip(F,K))
        boundary=tuple(tuple(x&y for x,y in zip(row[:3],self.edges)) for row in R)
        key=(boundary,E&self.edges[3],tuple(projections),ident,block,used,matches,self.moments(F,K))
        return (R,D,C,key)
    def cover(self,h,refs):
        need(type(refs) is list,'cover node')
        self.P.mon.pay(len(refs),'records')
        indices=[range(len(z.accepted)) for z in self.children] if self.children else [range(len(self.L))]*h
        self.accepted=[]; table=defaultdict(list)
        for ref in refs:
            need(type(ref) is list and len(ref)==len(indices) and
                 all(type(i) is int and i in g for i,g in zip(ref,indices)),'bad pointer')
            a=self.make(tuple(ref),h)
            need(a is not None,'infeasible pointer')
            self.accepted.append(a); table[a[3]].append(a[2])
            self.P.mon.cap('front',len(table[a[3]]))
        for p in product(*indices):
            q=self.make(p,h)
            if q:
                self.P.mon.pay(len(table[q[3]]))
                need(any(all(v<=w for v,w in zip(c,q[2])) for c in table[q[3]]),'uncovered product')

class Reviewer:
    def __init__(self,d,mon):
        self.mon=mon; self.d=d
        caps(d,mon)
        self.L=reverse_leaves(d); self.nodes=[]
        U,parts=_pins(d,self.L); E={x:s for part,s in parts for x in part}
        for x in d.get('must',[]): U.setdefault(x,set(range(len(self.L))))
        F=defaultdict(set); K=defaultdict(set)
        for i,L in enumerate(self.L):
            for u,f,k,e in L:
                for z in f: F[z].add(i)
                for z in k: K[z].add(i)
        self.bans,self.guards=footprint(d['rule'])
        for z in d['bans']: F.setdefault(z,set(range(len(self.L))))
        for t,g in self.guards:
            if t:
                for z in g: K.setdefault(z,set(range(len(self.L))))
        self.sites=(U,F,K,E)
        self.root=Cut(self,d['tree'] if d.get('tree') is not None else _bisect(0,len(self.L)))
        self.occ=[s.edges[2]|s.done[2] for s in self.nodes]
        self.n=sum(int(w) for (y,r,m),(w,c) in self.root.scan(None,(),0).items() if y is not None)
        self.T=sum(w for b in [None,*d['bans']] for w,_ in self.root.scan(b,(),2).values())
    def test(self,M,C,x=None):
        N,S,prices=M; W=defaultdict(int); T=defaultdict(int); p={}
        for (_,_,m),n in N: T[m]+=n
        for (_,_,_,m),w in S: W[m]+=w
        for (_,_,_,m),c in prices: p[m]=min(p.get(m,c),c)
        eq={}; error=self.T
        for m,n in T.items():
            active=[j for j in range(len(C)) if m>>j&1]
            if min((C[j] for j in active),default=None)!=p.get(m): return False
            u=sum((x[j] for j in active),Q(0)) if x is not None else Q(W[m],n)
            eq[m]=u; error+=u*(n*u-2*W[m])
        return not error and (x is not None or supports(eq,len(C)))
    def witness(self,a):
        d=self.d; p=a['plan']; archive=a['archive']
        need(type(archive) is list,'archive')
        if p is None:
            need(not archive,'negative archive'); return
        fields(p,'policy rows bans assignment value')
        h=len(archive)
        need(type(p['rows']) is list and len(p['rows'])==h and 0<h<=d['H'] and p['bans']==d['bans'],'length')
        self.mon.cap('arity',h)
        arcs={e['id']:e for e in d['arcs']}
        rows=[]; tasks=set()
        for ids,r in zip(archive,p['rows']):
            line,E=_restore(d,ids,r,arcs)
            rows.append(line); tasks.update(E)
        choices=set(tuple(map(tuple,r)) for r in archive)
        need(len(choices)==h,'distinct rows')
        for g,b in d.get('limits',[]): need(len({tuple(q[j] for j in g) for q in choices})<=b,'projection')
        assign=p['assignment']; need(type(assign) is dict and assign.keys()==tasks,'jobs')
        for j,s in assign.items(): need(s in d['eligible'][j],'pool choice')
        for s,k in Counter(assign.values()).items(): need(k<=d['pools'][s],'seats')
        F,K,x,C=zip(*rows)
        need(self.test(self.root.moments(F,K),C,x),'all-history equations')
        return rows
