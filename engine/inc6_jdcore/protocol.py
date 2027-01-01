"""Wire grammar, routing rules, deterministic resource accounting."""
from collections import Counter
from fractions import Fraction as Q
from math import lcm
from .uc_contract import need

class Limit(RuntimeError):pass
class Unsupported(ValueError):pass
class Inconclusive(ValueError):pass
class Rejected(ValueError):pass

DEFAULT=dict(arity=8,joins=800000,trials=1500000,width=2048,steps=2000000,states=500000,columns=100000,days=32,bits=128000000)
class Meter:
    def __init__(self,limits=None):
        self.limits=dict(DEFAULT);self.c=Counter()
        if limits is not None:
            need(type(limits) is dict and limits.keys()<=DEFAULT.keys()
                 and all(type(n) is int and n>=0 for n in limits.values()),'limits')
            self.limits.update(limits)
    def check(self,key,n):
        if n>self.limits[key]:raise Limit(f'{key}={n} > {self.limits[key]}')
    def __call__(self,key,n=1):
        self.c[key]+=n
        if key in self.limits:self.check(key,self.c[key])
    def peak(self,key,n):
        self.c[key]=max(n,self.c[key])
        if key in self.limits:self.check(key,n)

def unit(d):
    return lcm(*(Q(e['cost']).denominator for e in d['arcs']),
               *(Q(e.get('fee',0)).denominator for L in d['rule']['layers'] for s in L for e in s['edges']))
def arity(d,L,n):
    return min(d['H'],n,1<<len({(j,y) for menu in L for k in menu for j in (1,2) for y in k[j]}))
def token(k):return tuple(tuple(sorted(s)) for s in k)
def select(d,mode):
    n=len(d['demands'])
    comb=any(b==1 for I,b in d.get('limits',[])) and n>2
    def tree(i,j):
        if i+1==j:return i
        m=j-1 if comb else (i+j)//2
        return [tree(i,m),tree(m,j)]
    t=d.get('tree')
    shape='given' if t!=None else ('left' if comb else 'balanced')
    if t==None:t=tree(0,n)
    method=('pair' if len(d['rule']['layers'])==1 and d['H']<=3 else 'dag') if mode=='auto' else mode
    return t,shape,method
