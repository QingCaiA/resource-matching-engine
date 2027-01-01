"""Shared syntax, resource limits and type conventions. Python >=3.11."""
import sys, json, hashlib, importlib.util
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from .uc_contract import read, save, blob, num, fields, nat, names, need, validate_input, result

Z=frozenset()
class Limit(Exception): pass
class Unsupported(Exception): pass

class Meter:
    def __init__(self,**kw):
        self.cfg=dict(work=4000000,front=4000,belief=200000,columns=5000,arity=6,scc=18,letters=18,records=180000,alphabet=4096)
        need(set(kw)<=self.cfg.keys(),"limit option")
        for k,v in kw.items(): self.cfg[k]=nat(v)
        self.used=defaultdict(int)
        self.maxima=defaultdict(int)
    def cap(self,k,n):
        self.maxima[k]=max(n,self.maxima[k])
        if n>self.cfg[k]: raise Limit(f"{k} {n}>{self.cfg[k]}")
    def pay(self,n=1,k='work'):
        self.used[k]+=n
        if self.used[k]>self.cfg[k]: raise Limit(f"{k} >{self.cfg[k]}")
    def report(self): return dict(used=dict(self.used),peak=dict(self.maxima))

def digest(d): return hashlib.sha256(blob(d)).hexdigest()
def ordkey(k): return tuple(tuple(sorted(x)) for x in k)
def check(d,mode,mem):
    if mode not in ('finite','repeat'): raise Unsupported('finite or repeat')
    if mem is not None: need(nat(mem)>0,'write alphabet size')
    if mode=='finite': validate_input(d)
    else:
        # A cyclic last edge points to a first-layer state. Validate all other fields as usual.
        r=d['rule']; L=r['layers']
        for s in L[-1]:
            for e in s['edges']: need(nat(e['to'])<len(L[0]),'wrap target')
        last=[dict(s,edges=[dict(e,to=0) for e in s['edges']]) for s in L[-1]]
        validate_input(dict(d,rule=dict(r,layers=L[:-1]+[last])))

def caps(d,mon):
    # Explicit conservative corridor budgets before calling either archive compiler.
    adj=defaultdict(list); rev=defaultdict(list)
    for e in d['arcs']:
        adj[e['src']].append(e['dst']); rev[e['dst']].append(e['src'])
    def reach(v,g):
        q=[v]; z={v}
        for x in q:
            for y in g[x]:
                if y not in z: z.add(y); q.append(y)
        return z
    for s,t in d['demands']:
        V=reach(s,adj)&reach(t,rev)
        if not V: continue
        L=set()
        for e in d['arcs']:
            if e['src'] in V and e['dst'] in V:
                if e.get('channel')!=None: L.add(('u',e['channel']))
                for typ in ('cool','fail','tasks'): L.update((typ,x) for x in e.get(typ,()))
        mon.cap('letters',len(L))
        g=max(len(reach(x,adj)&reach(x,rev)) for x in V)
        mon.cap('scc',g)
        # Preflight on potentially large SCCs, the real budget still applies at cuts.
        if g>8 or len(L)>14:
            if len(V)*(1<<(g+len(L)))>mon.cfg["work"]: raise Limit("corridor bound")

def footprint(rule):
    bans=set(); tests=set(); Ls=rule['layers']
    # Phase zero is also used for reset. Initial membership and incoming
    # labelled edges are separate tests. Fees do not affect support.
    for t,L in enumerate(Ls):
        incoming=defaultdict(set)
        for i,r in enumerate(Ls[t-1]):
            for e in r['edges']:
                label=tuple(frozenset(e[k]) if k in e else None for k in ('fail','cool'))
                incoming[e['to']].add((i,label))
        groups=defaultdict(set)
        for i,s in enumerate(L):
            if s['ban'] is not None:
                groups[s['obs'],t==0 and i in rule['initial'],frozenset(incoming[i])].add(s['ban'])
            for e in s["edges"]:
                for i,k in enumerate(("fail","cool")):
                    if k in e: tests.add((i,frozenset(e[k])))
        bans.update(frozenset(x) for x in groups.values())
    return frozenset(bans),frozenset(tests)

def static_data(d,L):
    F=defaultdict(set); K=defaultdict(set)
    for i,col in enumerate(L):
        for _,f,k,_ in col:
            for name in f: F[name].add(i)
            for name in k: K[name].add(i)
    # Even never-emitted names participate in bans and in equality tests.
    allI=set(range(len(L)))
    for name in d['bans']: F.setdefault(name,allI)
    B,G=footprint(d['rule'])
    for t,X in G:
        if t:
            for name in X: K.setdefault(name,allI)
    return F,K,B,G

def compile_game(rule,rows):
    """Convert to public observation and action-indexed hidden relations."""
    C=[Q(x['cost']) for x in rows]
    X=[(set(x['fail']),set(x['cool'])) for x in rows]
    compatible=[[not (k&r) for f,r in X] for _,k in X]+[[True]*len(X)]
    layers=[]
    for L in rule['layers']:
        layer=[]
        for s in L:
            acts=[]
            for f,k in X:
                acts.append(tuple((e['to'],Q(e.get('fee',0))) for e in s['edges']
                   if s['ban'] not in f and ('fail' not in e or set(e['fail'])==f)
                   and ('cool' not in e or set(e['cool'])==k)))
            layer.append((s['obs'],acts))
        layers.append(layer)
    return layers,compatible,C

def weights(eqs,h):
    from .decide import unique_system
    eq=[(tuple(m>>j&1 for j in range(h))+(0,),w) for m,w in eqs.items()]
    for k in range(1,h+1):
        for S in combinations(range(h),k):
            sol=unique_system(eq+[(tuple(int(j==i) for j in range(h))+(-1,),0) for i in S],h+1)
            if sol and sol[-1]>0 and min(sol[:-1])>=sol[-1]: return sol[:-1]
