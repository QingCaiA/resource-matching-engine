"""Normalize service obligations. Attach late cyclic transitions after reversible source translation."""
from .access import *
from .source.check import verify_front
from .source.codec import translate
from .source.schema import Unsupported as SourceUnsupported
from .hz_index import descriptor,review_audit

class Rejected(ValueError): pass
def protocol(obj,mode=None,memory=None,full=None,limits=None):
    need(type(obj) is dict,'object')
    if 'problem' in obj:
        fields(obj,'problem','request')
        d=obj['problem']; r=obj.get('request',{})
    else: d=obj; r={}
    need(type(r) is dict and type(d) is dict,'problem and request')
    if set(r)-{'mode','memory','full','queries','recover','histories','originals'}: raise Unsupported('unknown obligation')
    def use(k,v,default):
        if v is not None and k in r: need(blob(v)==blob(r[k]),'conflicting '+k)
        return r.get(k,v if v is not None else default)
    mode=use('mode',mode,'finite')
    if mode=='repeat': mode='period'
    if mode not in ('finite','period','mean','total'): raise Unsupported('objective')
    P=parse(use('memory',memory,None))
    if not P and mode in ('mean','total'): raise Unsupported('mean and total require a finite alphabet')
    if 'domain' not in d and 'arcs' in d: d=dict(d,domain='paths')
    if d.get('domain') not in ('paths','options','schedule','matching','mixed'): raise Unsupported('input domain')
    if 'rule' not in d: raise Unsupported('requires explicit rule')
    if 'histories' in r or 'originals' in r:
        if d['domain']!='paths': raise Unsupported('source histories need native paths')
        need(type(r.get('histories',[])) is list and type(r.get('originals',[])) is list,'history request')
        for q in r.get('histories',[]):
            fields(q,'','ids ban' if 'ids' in q else 'y ban rank')
            if 'y' in q: names(q['y'])
        for j in r.get('originals',[]): nat(j)
    full=use('full',full,False if mode!='finite' or P else True)
    need(type(full) is bool,'ledger')
    need(type(r.get('queries',[])) is list,'queries')
    for q in r.get('queries',[]):
        fields(q,'','y ban')
        names(q.get('y',[]))
        need(q.get('ban') is None or q['ban'] in d['bans'],'ban')
    indices=r.get('recover','all')
    need(indices=='all' or type(indices) is list and all(nat(j)>=0 for j in indices),'recover')
    mon=Meter(**(limits or {}))
    if P: mon.cap('alphabet',P.K)
    return d,r,mode,P,full,mon

def project(d,mode,generate=False,front=None):
    base=d
    if d['domain']=='paths':
        need(front is None,'extra compiler')
        path=d
    else:
        if mode!='finite':
            layers=d['rule']['layers']
            last=[dict(s,edges=[dict(e,to=0) for e in s['edges']]) for s in layers[-1]]
            base=dict(d,rule=dict(d['rule'],layers=layers[:-1]+[last]))
        if generate:
            from .source.build import prove
            front=prove(base)
        path=verify_front(base,front)
        need(blob(path['rule'])==blob(base['rule']),'rule translation')
        path=dict(path,rule=d['rule'])
    check(path,'finite' if mode=='finite' else 'repeat',None)
    if mode=='total' and (any(num(e['cost'])<0 for e in path['arcs']) or
            any(num(e.get('fee',0))<0 for L in path['rule']['layers'] for s in L for e in s['edges'])):
        raise Unsupported('total requires nonnegative costs and surcharges')
    return path,base,front

def bind(d,mode,P,full):
    return dict(input=digest(d),mode=mode,port=P.wire() if P else None,full=full)
def number(v):
    return float("inf") if v=="inf" else num(v)
def oldmode(mode): return 'finite' if mode=='finite' else 'repeat'
