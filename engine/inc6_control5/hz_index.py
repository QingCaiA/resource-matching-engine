"""Point query and polynomial delay enumeration under bounded cut parameters."""
from .hz_common import *

def descriptor(d):
    return {'format':'HORIZON/index-1','static':{k:v for k,v in d.items() if k not in ('rule','B')}}

class Index:
    def __init__(self,d,mon,prepared=None):
        from .compile_paths import routes,balanced,Problem
        self.mon=mon; caps(d,mon)
        L=prepared.L if prepared else [routes(d,s,t)[0] for s,t in d['demands']]
        tree=d.get('tree') if d.get('tree') is not None else balanced(list(range(len(L))))
        self.P=P=prepared if prepared else Problem(d,L,tree)
        support=defaultdict(set)
        for i,l in enumerate(L):
            for _,_,k,_ in l:
                for x in k: support[x].add(i)
        self.alpha=frozenset(support)
        for v in P.nodes:
            v.visible=frozenset(x for x,I in support.items() if I&v.I and I-v.I)
            v.finish=frozenset(x for x,I in support.items() if I<=v.I and
                               (v.i is not None or I&v.A.I and I&v.B.I))

    def run(self,yes,no,b=None):
        if not yes<=self.alpha or yes&no: return Q(0),None,None
        for v in self.P.nodes:
            tab={}
            def emit(u,k,e,w,c,p):
                self.mon.pay()
                if not v.must<=u or not (v.finish&yes)<=k or not v.seats(e): return
                key=u&v.U,k&v.visible,e&v.E
                if key in tab:
                    a,m,r=tab[key]; w+=a
                    if m<=c: c,p=m,r
                tab[key]=w,c,p
            if v.i is not None:
                for (u,f,k,e),(n,w,c,paths) in self.P.L[v.i].items():
                    if b not in f and not k&no: emit(u,k,e,w,c,{v.i:list(paths)})
            else:
                for (u,k,e),(a,m,r) in v.A.db.items():
                    for (z,l,g),(w,c,p) in v.B.db.items():
                        self.mon.pay()
                        if not u&z: emit(u|z,k|l,e|g,a*w,m+c,r|p)
            v.db=tab
        if not tab: return Q(0),None,None
        w,c,p=next(iter(tab.values()))
        return w,c,[p[j] for j in range(len(self.P.L))]

    def lookup(self,y=(),ban=None):
        y=frozenset(names(list(y))); need(ban is None or ban in self.P.d['bans'],'unknown ban')
        need(not y or self.run(y,self.alpha-y)[0]>0,'unknown original history')
        w,c,p=self.run(Z,y,ban)
        return str(w),str(c) if c is not None else None,p

    def expand(self):
        ys={()}; stack=[(Z,Z)]; alpha=sorted(self.alpha)
        while stack:
            a,b=stack.pop()
            if not self.run(a,b)[0]: continue
            i=len(a)+len(b)
            if i<len(alpha): stack.extend([(a|{alpha[i]},b),(a,b|{alpha[i]})])
            else:
                ys.add(tuple(sorted(a)))
                self.mon.cap('columns',len(ys)*(1+len(self.P.d['bans'])))
        self.mon.cap('columns',len(ys)*(1+len(self.P.d['bans'])))
        rows=[]
        for y in sorted(ys):
            for b in [None,*self.P.d['bans']]:
                w,c,_=self.run(Z,set(y),b)
                rows.append(dict(y=list(y),ban=b,mass=str(w),cost=str(c) if c is not None else None))
        return rows

def review_audit(a,R):
    A=a['audit']
    if type(A) is dict:
        need(blob(A)==blob(descriptor(R.d)),'index payload')
        return
    need(type(A) is list,'ledger type')
    R.mon.cap('columns',len(A))
    # Independent enumeration by local sets with an output cap is unsafe when
    # many partial words cannot extend. Query prefixes from the reverse leaves instead.
    def scan(x,y,ban):
        for v in R.nodes:
            def options():
                if not v.children:
                    for t,(n,w,c) in R.L[v.ix].items():
                        if not t[2]&y and ban not in t[1]: yield t,w,c
                else:
                    l,r=v.children
                    for a,(w,c) in l.q.items():
                        for b,(z,p) in r.q.items():
                            R.mon.pay()
                            if not a[0]&b[0]: yield tuple(map(frozenset.union,a,b)),w*z,c+p
            D={}
            for t,w,c in options():
                R.mon.pay()
                if not x&v.new[2]<=t[2]: continue
                k=v.group(t)
                if k is None: continue
                key=k[0],Z,k[2],k[3]
                if key in D:
                    n,p=D[key]; w+=n; c=min(c,p)
                D[key]=w,c
            v.q=D
        return next(iter(D.values()),(Q(0),None))
    alphabet=sorted({x for L in R.L for _,_,k,_ in L for x in k},reverse=True)
    todo=[(Z,Z)]; pending={()}
    while todo:
        a0,a1=todo.pop()
        if not scan(a0,a1,None)[0]: continue
        j=len(a0)+len(a1)
        if j==len(alphabet):
            pending.add(tuple(sorted(a0)))
            need(len(pending)<=len(A),'missing history')
        else: todo.extend([(a0,a1|{alphabet[j]}),(a0|{alphabet[j]},a1)])
    bans=[None,*R.d['bans']]
    need(len(pending)*len(bans)==len(A),'column count')
    for y in sorted(pending):
        for b in bans:
            w,c=scan(Z,set(y),b)
            # The caller requires the same deterministic order as ONECOVER.
            yield dict(y=list(y),ban=b,mass=str(w),cost=None if c is None else str(c))

