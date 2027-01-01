"""Standalone verification: verify_fixed needs no table search certificate."""
from .wire import *
from .hz_check import Reviewer
from .challenge import Review
from .hz_referee import replay,challenge
from .reverse_price import choices

def show(d,a,M,mode,P,full):
    fields(a,'n archive plan audit')
    need(nat(a['n'])==M.n,'number of original rows')
    need(isinstance(a['audit'],list)==full,'ledger format')
    ledger=list(review_audit(a,M))
    if full: need(blob(ledger)==blob(a['audit']),'history')
    rows=M.witness(a)
    if rows is None: return
    v=number(a['plan']['value'])
    need(d.get('B') is None or v<=num(d['B']),'budget')
    pol=a['plan']['policy']
    if P: return Review(d['rule'],rows,P,mode,M.mon).actual(pol,v)
    need(replay(d['rule'],rows,pol,oldmode(mode),None,M.mon)==v,'wrong charge')

def verify_fixed(obj,a,*,front=None,**kw):
    source,r,mode,P,full,mon=protocol(obj,**kw)
    d,base,f=project(source,mode,front=front)
    if f is not None: a=translate(base,a,f,prepared=d)
    need(a['plan'] is not None,'a real table is required')
    show(d,a,Reviewer(d,mon),mode,P,full)
    return True

def verify_all(obj,a,p,*,report=None,**kw):
    try: return independent(obj,a,p,report,**kw)
    except (Limit,MemoryError,RecursionError,Unsupported): raise
    except (TypeError,KeyError,IndexError,AttributeError,ValueError,ArithmeticError,StopIteration) as e:
        raise Rejected(str(e)) from e

def independent(obj,a,p,report,**kw):
    source,r,mode,P,full,mon=protocol(obj,**kw)
    fields(p,'format contract front proof')
    need(blob(p['contract'])==blob(bind(source,mode,P,full)),'contract')
    d,base,f=project(source,mode,front=p['front'])
    if f is not None: a=translate(base,a,f,prepared=d)
    b=p['proof']
    if p['format']!='MEMORY5/cover':raise ValueError('cover required')
    else:
        need(p['format']=='MEMORY5/cover','proof type')
        fields(b,'square levels')
        R=Reviewer(d,mon); R.clones=bool(P and P.clones)
        nstates=show(d,a,R,mode,P,full)
        if report is not None: report.update(reachable_product=nstates)
        need(str(R.T)==b['square'],'second moment')
        n=len(a['archive']); l=n or min(R.n,d['H'])
        mon.cap('arity',l)
        need(type(b['levels']) is list and len(b['levels'])==l,'missing length')
        for h,tab in enumerate(b['levels'],1):
            need(type(tab) is list and len(tab)==len(R.nodes),'missing cut')
            choices(R,h)
            for node,refs in zip(R.nodes,tab): node.cover(h,refs)
            for T,_,C,key in R.root.accepted:
                if not R.test(key[-1],C): continue
                bound=a['plan']['value'] if h==n else d.get('B')
                cap=number(bound) if bound is not None else None
                rows=[(fail,cool,None,c) for (_,fail,cool,_),c in zip(T,C)]
                if P: better=Review(d['rule'],rows,P,mode,mon).beats(cap,h==n)
                else: better=challenge(d['rule'],rows,oldmode(mode),None,cap,h==n,mon)
                need(not better,'a shorter or cheaper table survives')
    if report is not None: report.update(mon.report())
    return True

