"""Forward SCC DP, raw single-row statistics, and supports for an arbitrary binary tree."""
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd,lcm
from .uc_contract import need
Z=frozenset()
NIL=(Z,Z,Z,Z)
def union(xs): return Z.union(*xs)
def mix(a,b): return tuple(x|y for x,y in zip(a,b))
def pretty(k): return [sorted(x) for x in k]
def flood(s,A):
    todo=[s]; reached={s}
    while todo:
        for v in A[todo.pop()]:
            if v not in reached:
                reached.add(v); todo.append(v)
    return reached
def add(D,k,n,w,c,ids):
    if k in D:
        m,v,p,old=D[k]
        n+=m; w+=v
        if (p,old)<(c,ids): c,ids=p,old
    D[k]=(n,w,c,ids)
def arc_key(e):
    return (frozenset([e["channel"]]) if e.get("channel") is not None else Z,*(frozenset(e.get(a,[])) for a in ("fail","cool","tasks")))
def routes(d,s,t,meter):
    a=defaultdict(set); b=defaultdict(set)
    E=[e for e in d["arcs"] if e["src"]!=t and e["dst"]!=s]
    for e in E:
        a[e["src"]].add(e["dst"]); b[e["dst"]].add(e["src"])
    V=flood(s,a)&flood(t,b)
    if t not in V: return {},{"scc":0,"effects":0,"states":0,"trials":0}
    out=defaultdict(list)
    alphabet=NIL
    for e in E:
        if e["src"] in V and e["dst"] in V:
            k=arc_key(e)
            out[e["src"]].append((e["dst"],k,Q(e["cost"]),Q(e["weight"]),e["id"]))
            alphabet=mix(alphabet,k)
    rank={}; comp={}
    for u in V:
        A=flood(u,a)&V; B=flood(u,b)&V
        comp[u]=A&B; rank[u]=len(B-A)
    layers=[{} for _ in range(len(V)+1)]
    layers[1][s,frozenset([s]),NIL]=(1,Q(1),Q(0),())
    done={}; states=trials=0
    for i,layer in enumerate(layers):
        states+=len(layer)
        for (v,seen,k),(n,w,c,ids) in layer.items():
            if v==t:
                add(done,k,n,w,c,ids)
                continue
            for u,g,p,m,label in out[v]:
                meter('states'); trials+=1
                if u in seen or g[0]&k[0]: continue
                used=(seen&comp[u])|{u}
                r=rank[u]+len(used)
                need(r>i,"SCC rank")
                add(layers[r],(u,used,mix(g,k)),n,w*m,c+p,ids+(label,))
        layer.clear()
    return done,dict(scc=max(map(len,comp.values())),effects=sum(map(len,alphabet)),states=states,trials=trials,classes=len(done))

def match(d,E):
    # One boolean test for counting, one assignment when restoring.
    slots={}
    def aug(x,vis):
        for p in d["eligible"][x]:
            for j in range(min(len(E),d["pools"][p])):
                y=(p,j)
                if y not in vis:
                    vis.add(y)
                    if y not in slots or aug(slots[y],vis):
                        slots[y]=x
                        return True
        return False
    for x in sorted(E):
        if not aug(x,set()): return None
    return {x:p for (p,_),x in slots.items()}

def balanced(xs):
    if len(xs)==1: return xs[0]
    m=len(xs)//2
    return [balanced(xs[:m]),balanced(xs[m:])]

def scope_data(d,L):
    U=defaultdict(set); E=defaultdict(set); G=defaultdict(set)
    for i,rows in enumerate(L):
        for u,f,k,e in rows:
            for a in u: U[a].add(i)
            for a in e: E[a].add(i)
    for a in E:
        for p in d["eligible"][a]:
            G[(0,a)].add((1,p)); G[(1,p)].add((0,a))
    scopes={}
    for a in E:
        if a not in scopes:
            block={b for tag,b in flood((0,a),G) if not tag}
            target=union(E[b] for b in block)
            for b in block: scopes[b]=target
    return U,scopes,[(set(I),v) for I,v in d.get("limits",[])]

class Node:
    def __init__(self,P,t):
        self.P=P; self.i=t if type(t) is int else None
        if self.i is None:
            self.A,self.B=[Node(P,x) for x in t]
            I=self.A.I|self.B.I
        else: I={t}
        self.I=I
        U,E,J=P.scopes
        self.U=frozenset(x for x,S in U.items() if S&I and S-I)
        self.E=frozenset(x for x,S in E.items() if S&I and S-I)
        self.J=tuple(i for i,(S,b) in enumerate(J) if S&I and S-I and b<P.d["H"])
        def here(S):
            return S<=I and (self.i is not None or (S&self.A.I and S&self.B.I))
        self.must=frozenset(x for x in P.d.get("must",[]) if here(U.get(x,P.all)))
        self.test={i:b for i,(S,b) in enumerate(J) if here(S) and b<P.d["H"]}
        self.pos=len(P.nodes)
        P.nodes.append(self)
        self.ok={}
        self.stats={}
    def seats(self,e):
        closed=e-self.E
        if closed not in self.ok: self.ok[closed]=match(self.P.d,closed) is not None
        return self.ok[closed]
    def count(self):
        def emit(k,n,w,c,ids):
            u,f,k,e=k
            if self.must<=u and self.seats(e):
                add(self.stats,(u&self.U,f,k,e&self.E),n,w,c,ids)
        if self.i is not None:
            for key,v in self.P.L[self.i].items(): emit(key,*v)
        else:
            for l,(n,w,c,_) in self.A.stats.items():
                for r,(m,v,p,_) in self.B.stats.items():
                    self.P.meter('states')
                    if not l[0]&r[0]: emit(mix(l,r),n*m,w*v,c+p,())
    def metrics(self):
        return dict(U=len(self.U),E=len(self.E),J=len(self.J),stats=len(self.stats))

class Problem:
    def __init__(self,d,L,t):
        self.d=d; self.L=L; self.all=set(range(len(L)))
        self.tree=t; self.scopes=scope_data(d,L)
        self.nodes=[]
        self.root=Node(self,t)
        self.bound=None if d.get("B") is None else Q(d["B"])
        # Cheap upper bound on the number of possible relative prices.
        dif=[c-min(r[2] for r in row.values()) for row in L for _,_,c,_ in row.values()]
        unit=lcm(*(v.denominator for v in dif))
        g=gcd(*(int(v*unit) for v in dif)) or 1
        self.span=sum(int(v*unit)//g for v in dif)
    def ledger(self):
        for v in self.nodes: v.count()
        rows=self.root.stats
        self.n=sum(z[0] for z in rows.values())
        self.audit=[]
        for y in sorted({()}|{tuple(sorted(k)) for _,_,k,_ in rows}):
            self.meter.check('columns',len(self.audit)+1+len(self.d['bans']))
            for b in [None]+self.d["bans"]:
                good=[rows[r] for r in rows if not r[2].intersection(y) and b not in r[1]]
                c=min((r[2] for r in good),default=None)
                self.audit.append(dict(y=list(y),ban=b,mass=str(sum((r[1] for r in good),Q(0))),cost=None if c is None else str(c)))

