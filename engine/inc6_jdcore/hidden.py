"""Symbolic policy game and threshold transfer. The AP hull is never used as a witness."""
from math import gcd
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from .uc_contract import num as number
from typing import NamedTuple

class AP(NamedTuple):
    lo:int
    hi:int
    gap:int
    def hull(a,b):
        return AP(min(a.lo,b.lo),max(a.hi,b.hi),gcd(a.gap,b.gap,a.lo-b.lo))
    def shift(a,k):return AP(a.lo+k,a.hi+k,a.gap)
    def size(a):return 1+(a.hi-a.lo)//(a.gap or 1)
    def rank(a,v):return max(0,min(a.size(),(v-1-a.lo)//(a.gap or 1)+1))
def point(x):return AP(x,x,0)
def floors(n,m,a,b):
    """Sum floor((a*i+b)/m) for 0<=i<n. All arguments nonnegative, m positive."""
    z=0
    while n:
        qa,a=divmod(a,m)
        qb,b=divmod(b,m)
        z+=qa*(n*(n-1)//2)+qb*n
        # Count pairs (i,j) with 0<=i<n and 1<=j<=(a*i+b)/m by y instead.
        if not a or a*(n-1)+b<m:break
        n,b=divmod(a*n+b,m)
        m,a=a,m
    return z

def rank2(A,D,z):
    """Number of pairs in two APs with sum <= z. No enumeration of either AP."""
    z-=A.lo+D.lo
    if z<0:return 0
    n,m=A.size(),D.size()
    a,b=A.gap or 1,D.gap or 1
    rows=min(n,z//a+1)
    full=min(rows,max(0,(z-(m-1)*b)//a+1))
    return full*m+rows-full+floors(rows-full,b,a,z-a*(rows-1))

def hits(A,width):
    return min(A.size(),(width+A.gap-1)//A.gap if A.gap else int(width>0))
def put(m,i,a):m[i]=m[i].hull(a) if i in m else a
def dot(f,c):return sum(x*y for x,y in zip(f,c))
def raise_fee(m,q,v):
    if q not in m or m[q]<v:m[q]=v

class Game:
    """Post-observation nodes normalized only within a visible block.
    Each count vector maps to a hull of tolls of all executable terminal branches.
    """
    def __init__(self,rule,keys,U,meter):
        self.keys=keys
        L=rule['layers']
        self.T=len(L);h=len(keys)
        self.edges=[]
        self.masks=[]
        for layer in L:
            rows=[]
            for q in layer:
                moves=[{} for _ in keys]
                for e in q['edges']:
                    mask=0
                    for j,(_,f,c) in enumerate(keys):
                        if q['ban'] in f or ('fail' in e and set(e['fail'])!=f) or ('cool' in e and set(e['cool'])!=c):continue
                        mask|=1<<j
                        raise_fee(moves[j],e['to'],int(number(e.get('fee',0))*U))
                    self.masks.append(mask)
                rows.append(moves)
            self.edges.append(rows)
        self.nodes=[]
        self.forms=[]
        self.layers=[]
        self.post=[]
        def split(t,y,vec):
            if t==len(L):return ((None,max(vec.values()),-1),)
            parts=defaultdict(dict)
            for q,w in vec.items():parts[L[t][q]['obs']][q]=w
            out=[]
            for o,m in sorted(parts.items()):
                b=max(m.values())
                g=choose(t,y,tuple(sorted((q,z-b) for q,z in m.items())))
                if g is None:return None
                out.append((o,b,g))
            return tuple(out)
        def collect(branches,j=None):
            bucket={}
            for o,delta,g in branches:
                sub={(0,)*h:point(0)} if g<0 else self.forms[g]
                for f,a in sub.items():
                    k=f if j is None else tuple(v+int(i==j) for i,v in enumerate(f))
                    meter('steps'); put(bucket,k,a.shift(delta))
            return bucket
        @lru_cache(None)
        def choose(t,y,z):
            meter('steps')
            moves={};forms={}
            for j,(_,f,c) in enumerate(keys):
                if y&c:continue
                nxt={}
                for q,v in z:
                    edges=self.edges[t][q][j]
                    if not edges:break
                    for dest,fee in edges.items():raise_fee(nxt,dest,v+fee)
                else:
                    branches=split(t+1,c,nxt)
                    if branches:
                        moves[j]=branches
                        for k,a in collect(branches,j).items():put(forms,k,a)
            if not moves:return None
            self.nodes.append(moves)
            self.layers.append(t)
            self.post.append((sorted(y),z))
            self.forms.append(forms)
            return len(self.nodes)-1
        self.start=split(0,frozenset(),{q:0 for q in rule['initial']})
        self.allforms=collect(self.start) if self.start else {}
        self.states=choose.cache_info().currsize
    def eval(self,c,policy=False):
        if not self.start:return None
        val=[];act=[]
        def block(bs):
            return max(z+(val[k] if k>=0 else 0) for _,z,k in bs)
        for m in self.nodes:
            v,j=min((c[j]+block(bs),j) for j,bs in m.items())
            val.append(v);act.append(j)
        if not policy:return block(self.start)
        # Controller shares successor lists, no per-history private data at execution.
        ptr={};lst=[];nodes=[]
        def insert(bs):
            if bs[0][2]<0:return -1
            key=tuple((o,k) for o,z,k in bs)
            if key not in ptr:
                ptr[key]=len(lst);lst.append(key)
            return ptr[key]
        insert(self.start)
        for p in lst:
            node={}
            for o,k in p:
                j=act[k]
                node[o]=[j,insert(self.nodes[k][j])]
            nodes.append(node)
        return block(self.start),dict(days=self.T,nodes=nodes)

def compile_tests(game,tests,U):
    h=len(game.keys)
    floors=[max(int(v*U) for m,v in tests.items() if m>>j&1) for j in range(h)]
    winners={m:[j for j,f in enumerate(floors) if m>>j&1 and f==int(v*U)] for m,v in tests.items()}
    fixed={tuple(int(i==j) for i in range(h)):point(f) for j,f in enumerate(floors)}
    return fixed,floors,winners


