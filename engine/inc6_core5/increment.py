"""One-generation cache. Local gate ordinals separate structural work from prices and offsets."""
from collections import defaultdict
from itertools import product
from fractions import Fraction as Q
from time import perf_counter_ns as now
from .uc_contract import blob,need,validate_input
from .compile_paths import routes,Problem,union,flood
from .build import partition
from .protocol import token,arity,select
from .source.check import verify_front
from .source.build import prove
from .source.schema import parse,topology

class Cache:
    def __init__(self,old):
        self.old=old or {}
        self.fresh={}
        self.changed=defaultdict(list)
        self.hits=defaultdict(int)
        self.stopped=defaultdict(int)
        self.avoided=defaultdict(int)
    def fetch(self,kind,node,key,fn,meter=None,work=None):
        addr=(kind,node)
        old=self.old.get(addr)
        if old is not None and old[0]==key:
            self.hits[kind]+=1
            self.avoided[kind]+=old[2]
            self.fresh[addr]=old
            return old[1]
        self.changed[kind].append(sorted(node) if isinstance(node,frozenset) else (str(node) if type(node)==tuple else node))
        start=meter.c[work] if work else 0
        value=fn()
        if old is not None and value==old[1]:self.stopped[kind]+=1
        self.fresh[addr]=(key,value,(meter.c[work]-start if work else 0))
        return value
    def report(self):
        return dict(rebuilt=dict(self.changed),hits=dict(self.hits),equal_after_rebuild=dict(self.stopped),
                    saved_attempts=dict(self.avoided),expired=len(self.old.keys()-self.fresh.keys()))

def menus(d,cache,tick):
    # Recompute *current* corridor, even for insertions joining two old dead ends.
    out=defaultdict(set);rev=defaultdict(set)
    for e in d["arcs"]:
        out[e["src"]].add(e["dst"]);rev[e["dst"]].add(e["src"])
    def walk(s,stop,g):
        reached={s};stack=[s]
        while stack:
            x=stack.pop()
            if x==stop:continue
            for y in g[x]-reached:
                reached.add(y);stack.append(y)
        return reached
    for i,(s,t) in enumerate(d["demands"]):
        V=walk(s,t,out)&walk(t,s,rev)
        E=[e for e in d["arcs"] if e["src"] in V and e["dst"] in V and e["src"]!=t and e["dst"]!=s]
        dep=blob([s,t,E])
        yield cache.fetch("routes",i,dep,lambda:routes(dict(arcs=E),s,t,tick),tick,"states")

def env(v,jobs):
    d=v.P.d
    T=jobs-v.E
    return (v.U,v.E,v.must,{x:tuple(d["eligible"][x]) for x in T},
            {p:d["pools"][p] for x in T for p in d["eligible"][x]})

def counts(P,v):
    v.count()
    return {k:(n,w,c,()) for k,(n,w,c,_) in v.stats.items()}

def table(P,v,h):
    flat=(0,)*h
    meter=P.meter
    buckets=defaultdict(list)
    want=set(v.J)|set(v.test)
    def emit(rows,E,classes,term):
        if not v.seats(E) or any(not v.must<=u for u,f,c in rows):return
        if any(len(set(classes[j]))>P.scopes[2][j][1] for j in want):return
        key=(tuple((u&v.U,f,c) for u,f,c in rows),E&v.E,tuple(classes[j] for j in v.J))
        buckets[key].append(term)
    if v.i is not None:
        menu=P.letters[v.i];alphabet=range(len(menu))
        cap=min([h]+[P.scopes[2][j][1] for j in want])
        def words(prefix,seen):
            if len(prefix)==h:
                yield prefix
                return
            for z in (alphabet if len(seen)<cap else sorted(seen)):
                yield from words(prefix+(z,),seen|{z})
        choices=words((),frozenset()) if cap<h else product(alphabet,repeat=h)
        for word in choices:
            meter("joins")
            K=[menu[j] for j in word]
            emit([k[:3] for k in K],union(k[3] for k in K),dict.fromkeys(want,partition(word)),word)
    else:
        small,big=sorted((v.A,v.B),key=lambda c:len(c.table))
        bad=defaultdict(int)
        for j,(A,*_) in enumerate(small.table):
            for pos,(U,*_) in enumerate(A):
                for x in U:bad[pos,x]|=1<<j
        full=(1<<len(small.table))-1
        for u,(A,E,R) in enumerate(big.table):
            mask=full
            for pos,(U,*_) in enumerate(A):
                for x in U:mask&=~bad.get((pos,x),0)
            while mask:
                j=mask.bit_length()-1;mask^=1<<j
                meter("joins")
                B,F,S=small.table[j]
                equiv={a:partition(zip(R.get(a,flat),S.get(a,flat))) for a in want}
                rows=[tuple(x|y for x,y in zip(r,s)) for r,s in zip(A,B)]
                emit(rows,E|F,equiv,(u,j) if big is v.A else (j,u))
    def order(k):
        a,e,r=k
        return tuple(map(token,a)),tuple(sorted(e)),r
    keys=[];terms=[]
    for A,E,R in sorted(buckets,key=order):
        keys.append((A,E,dict(zip(v.J,R))))
        terms.append(sorted(buckets[A,E,R]))
    return keys,terms

def compile_cached(d,t,meter,cache,clock,pairs):
    L,reports=pairs
    clock("corridors")
    P=Problem(d,L,t);P.meter=meter;P.reports=reports
    for v in P.nodes:
        data=(v.A.stats,v.B.stats) if v.i is None else (L[v.i],)
        key=(v.i,env(v,union(r[3] for w in data for r in w)),data)
        v.stats=cache.fetch("ledger",frozenset(v.I),key,lambda:counts(P,v),meter,"states")
    rows=P.root.stats
    P.n=sum(r[0] for r in rows.values())
    P.audit=[]
    for y in sorted({()}|{tuple(sorted(k)) for _,_,k,_ in rows}):
        meter.check("columns",len(P.audit)+1+len(d["bans"]))
        for b in [None]+d["bans"]:
            good=[rows[r] for r in rows if not r[2].intersection(y) and b not in r[1]]
            c=min((r[2] for r in good),default=None)
            P.audit.append(dict(y=list(y),ban=b,mass=str(sum((r[1] for r in good),Q(0))),cost=None if c is None else str(c)))
    meter.peak("columns",len(P.audit))
    P.h=h=arity(d,L,P.n);meter.peak("arity",h)
    P.letters=[sorted(M,key=token) for M in L]
    P.gates=[];P.roots={}
    clock("scope_and_ledger")
    if h:
        for v in P.nodes:
            if v.i is None:
                data=(v.A.table,v.B.table)
                jobs=union(e for X in data for _,e,_ in X)
            else:
                data=P.letters[v.i];jobs=union(r[3] for r in data)
            key=(h,v.i,env(v,jobs),tuple((j,P.scopes[2][j][1]) for j in v.J),v.test,data)
            v.table,branches=cache.fetch("join",frozenset(v.I),key,lambda:table(P,v,h),meter,"joins")
            v.start=len(P.gates)
            if v.i is not None:
                i=v.i;prices=[L[i][k][2] for k in P.letters[i]]
                for bucket in branches:
                    P.gates.append([("L",i,w,tuple(prices[j] for j in w)) for w in bucket])
            else:
                for bucket in branches:
                    P.gates.append([("P",v.A.start+a,v.B.start+b) for a,b in bucket])
        P.roots={P.root.start+j:A for j,(A,E,R) in enumerate(P.root.table)}
    clock("structural_gates")
    return P
