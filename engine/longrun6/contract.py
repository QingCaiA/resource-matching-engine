"""Raw obligations and resource accounts."""
import time,hashlib
from dataclasses import replace
from itertools import product
from math import prod
from .access import parse,step
from .uc_contract import *
from .source import schema
from .hz_common import Limit,Unsupported
class Rejected(Exception): pass
class Inconclusive(Exception): pass
INF=float('inf')
def digest(x):return hashlib.sha256(blob(x)).hexdigest()
def bits(x):return len(blob(x))*8
def cost(x):return INF if x=='inf' else num(x)
DEFAULT=dict(joins=18000,states=36000,width=2048,trials=60000,steps=120000,
 work=4000000,belief=200000,bits=160000000,proof_bits=160000000,packet_bits=160000000,
 plan_steps=1000000,arity=10,profiles=64,rows=4000,controllers=100000)
class Budget:
    def __init__(self,lim=None):
        if lim is None:lim={}
        need(type(lim)==dict and all(type(x) is int and x>=0 for x in lim.values()),'limits')
        if set(lim)-DEFAULT.keys():raise Unsupported('unknown resource limit')
        self.cfg={**DEFAULT,**lim};self.used={};self.peak={};self.hidden=False
    def cap(self,k,n):
        self.peak[k]=max(n,self.peak.get(k,0))
        if n>self.cfg[k]:raise Limit(f'{k} {n}>{self.cfg[k]}')
    def pay(self,n=1,k='work'):
        self.used[k]=v=n+self.used.get(k,0)
        if v>self.cfg[k]:
            if k=='controllers':raise Inconclusive('controller challenge unfinished')
            raise Limit(f'{k} {v}>{self.cfg[k]}')
    def report(self):return dict(counts=self.used,peak=self.peak)
def checked(x):
    if type(x) is list:
        for v in x:checked(v)
    elif type(x) is dict:
        for k,v in x.items():
            need(type(k) is str,'key')
            checked(v)
    else:need(type(x) in (type(None),int,bool,str),'JSON data')
class Contract:
    def __init__(self,raw,m):
        self.raw=raw;self.m=m
        checked(raw);m.cap('bits',bits(raw));need(type(raw) is dict,'object')
        if 'problem' in raw: fields(raw,'problem','request')
        d=raw.get('problem',raw);r=self.r=raw.get('request',{})
        need(type(r) is type(d) is dict,'input')
        if r.keys()-set('queries recover ledger full memory mode clock min_memory'.split()):
            raise Unsupported('output obligation')
        if r.get('memory') is None: raise Unsupported('explicit bounded memory required')
        P=self.P=parse(r['memory']);m.cap('width',len(P.sizes))
        self.mode=r.get('mode','finite')
        if self.mode=='repeat':self.mode='period'
        if self.mode not in ('finite','total','period','mean'):raise Unsupported('objective')
        c=r.get('clock','phase')
        if c not in ('phase','hidden'):raise Unsupported('clock')
        m.hidden=c=='hidden'
        self.minimum=r.get('min_memory',False);need(type(self.minimum) is bool,'minimum flag')
        need(type(r.get('full',False)) is bool,'full flag')
        self.full=r.get('ledger','full' if r.get('full',False) else 'index')
        if self.full not in ('full','index'):raise Unsupported('ledger')
        need('full' not in r or r['full']==(self.full=='full'),'ledger conflict')
        if 'rule' not in d:raise Unsupported('explicit rule required')
        if 'domain' not in d:
            kinds=[k for f,k in [('leaves','mixed'),('teams','schedule'),('arcs','paths')] if f in d]
            if d.get('blocks'):
                kinds.extend(k for f,k in [('edges','matching'),('options','options')] if all(f in z for z in d['blocks']))
            if len(kinds)!=1:raise Unsupported('ambiguous domain')
            d=dict(d,domain=kinds[0])
        self.d=d;self.rule=d['rule'];L=self.rule['layers'];src=d
        if self.mode!='finite':
            for s in L[-1]:
                for e in s['edges']:need(nat(e['to'])<len(L[0]),'wrap')
            last=[dict(s,edges=[dict(e,to=0) for e in s['edges']]) for s in L[-1]]
            src=dict(d,rule=dict(self.rule,layers=L[:-1]+[last]))
        self.src=src
        _,self.leaves=schema.parse(src)
        self.B=None if d.get('B') is None else num(d['B'])
        if self.mode=='total':
            for k,b in self.leaves:
                if any(num(e['cost'] if type(e) is dict else e[3])<0 for e in
                        b[dict(paths='arcs',options='options',matching='edges',schedule='offers')[k]]):
                    raise Unsupported('signed total')
            if any(num(e.get('fee',0))<0 for layer in L for s in layer for e in s['edges']):raise Unsupported('signed total')
        self.h=d['H'];m.cap('arity',self.h)
        self.Q=r.get('queries',[]);need(type(self.Q) is list,'queries')
        for z in self.Q:
            fields(z,'','y ban');names(z.get('y',[]))
            need(z.get('ban') is None or z['ban'] in d['bans'],'unknown ban')
        self.rec=r.get('recover','all')
        need(self.rec=='all' or type(self.rec) is list and all(nat(i)>=0 for i in self.rec),'recover')
        m.cap('profiles',P.K if self.minimum else 1);m.cap('width',max(P.sizes))
        m.pay(len(self.leaves)+len(d.get('limits',[]))+len(L),'plan_steps')
        self.R=max(1,self.h) if any(w and w[2] and n>1 for n,w in zip(P.sizes,P.write)) else 1
        self.scopes=[(set(g),v) for g,v in d.get('limits',[]) if v<self.h]
        self.lock=set().union(*(g for g,v in self.scopes if v==1))
        cells={}
        for i in range(len(self.leaves)):
            k=None if i in self.lock else tuple(j for j,(g,v) in enumerate(self.scopes) if i in g)
            cells.setdefault(k,[]).append(i)
        self.cells=list(cells.values());m.cap('width',len(self.cells))
        self.area=sum(len(s['edges'])+1 for z in L for s in z)
    def ports(self):
        if not self.minimum:return [self.P]
        return [replace(self.P,sizes=S) for S in sorted(product(*(range(1,n+1) for n in self.P.sizes)),key=lambda z:(prod(z),z))]
def recognize(raw,*,limits=None):
    C=Contract(raw,Budget(limits))
    return dict(route='longrun6',domain=C.d['domain'],atoms=C.cells,locked=sorted(C.lock),
                copies=C.R,clock='hidden' if C.m.hidden else 'phase',profiles=len(C.ports()),mode=C.mode)
