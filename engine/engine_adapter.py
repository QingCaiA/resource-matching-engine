"""PLANNER6-2. Dispatches by source and requested obligations only."""
from pathlib import Path
import sys,importlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
import planner6 as P
from planner6 import (read,save,blob,size,need,step,recover,result,tick,digest,
    Limit,Rejected,Unsupported,Inconclusive,Stop,graph,unpack,W,delta,apply_delta)

ROOT=Path(__file__).resolve().parent
LIVE={i for i in (1,2,4,5) if (ROOT/f'snapshot{i}.json').is_file()}

def choose(x,limits,session):
    if type(x)!=dict:return 3
    d=x.get('problem',x);r=x.get('request',{})
    if type(d)!=dict or type(r)!=dict:return 3
    if 'clock' in r or 'min_memory' in r:return 4
    if d.get('domain')=='conflict-1' or d.get('kind')=='pivot-v1':return 3
    if type(limits or {})!=dict:return 3
    lim=set(limits or {})
    rank='histories' in r or 'originals' in r
    special=(r.get('memory') is not None or r.get('mode','finite')!='finite'
             or r.get('ledger')=='index' or r.get('full') is False)
    if not special and not rank and d.get('H') in (1,2) and type(d.get('demands'))==list:
        n=len(d['demands'])
        if 3<=n<=12 and type(d.get('arcs'))==list and len(d['arcs'])==n*n:
            if backend(6).accepts(x):return 6
            if backend(7).accepts(x):return 7
    if 5 in LIVE and session and not rank and 'plan_steps' not in lim and 'arcs' in d and d.get('limits') and r.get('mode','finite')=='finite':
        # Direct channel/identity streams, including a change in controller bounds.
        D=d.get('demands')
        if type(D)==list and all(type(e)==dict and e.get('channel') and not e.get('cool')
            and [e.get('src'),e.get('dst')] in D for e in d.get('arcs') or []):return 5
    if special:
        if 2 in LIVE and not lim.intersection(W_EXTRA) and (rank or 'teams' in d):return 2
        return 3
    if 1 in LIVE and not lim.intersection(W_EXTRA) and type(d.get('rule'))==dict and d.get('H') in (1,2) and len(d['rule'].get('layers') or [])==1:
        return 1
    return 3

W_EXTRA={'plan_steps','packet_bits','proof_bits'}
def backend(i):
    if i==3:return P
    if i in (6,7):return importlib.import_module('pair6' if i==6 else 'assignment6')
    if i not in LIVE:raise Unsupported('module unavailable')
    return importlib.import_module({1:'sem6_planner',2:'complexity6',4:'longrun6',5:'inc6'}[i])
def kind(p):
    if 'link' in p:return 5
    return {'SEM6/P':1,'COMPLEXITY6':2,'LONGRUN6/1':4,'PAIR6':6,'PAIR6/RAW':7}.get(p.get('format'),3)
def query(a,y=(),ban=None,*,index=None):
    audit=a.get('audit')
    if type(audit)==dict and audit.get('format')=='FK6':return backend(4).query(a,y,ban,index=index)
    return P.query(a,y,ban,index=index)

def verify_all(raw,a,p,*,limits=None,service=None):
    try:
        i=kind(p);module=backend(i)
        if i==1:return module.check(P,raw,a,p,limits=limits,service=service)
        return module.verify_all(raw,a,p,limits=limits,service=service)
    except Exception as e:
        if type(e).__name__=='Limit':raise Limit(str(e)) from e
        if type(e).__name__=='Inconclusive':raise Inconclusive(str(e)) from e
        raise Rejected(str(e)) from e
verify=verify_all
def verify_service(raw,a,p,service,*,limits=None):
    if type(service)!=dict:raise Rejected('missing service receipt')
    return verify_all(raw,a,p,limits=limits,service=service)

def reconstruct(packet,base=None):
    try:
        if 'edit' in packet:
            if base is None:raise Rejected('missing base')
            i=kind(base)
            if i==5:return backend(5).reconstruct(packet,base)
            p=W.reconstruct(packet,base) if i==3 else apply_delta(base,packet)
            need(kind(p)==i,'patch across different delivery protocols')
            return p
        if kind(packet)==5:
            return backend(5).reconstruct(packet,base if base is not None and kind(base)==5 else None)
        return packet
    except Exception as e:raise Rejected(str(e)) from e

def receive(raw,a,packet,base=None,*,limits=None,service=None):
    if limits and 'packet_bits' in limits:
        W.before(limits['packet_bits'],'packet_bits',size(packet))
    p=reconstruct(packet,base)
    return verify_all(raw,a,p,limits=limits,service=service)

def _call(raw,limits,session):
    start=tick();stage='select';i=3
    old=session.i if session else None
    try:
        i=choose(raw,limits,session is not None)
        module=backend(i)
        if session is not None:
            instance=session.active if old==i else module.Session(P) if i==1 else module.Session()
        stage='backend'
        if session is not None:z=instance.run(raw,limits=limits)
        elif i==1:z=module.run(P,raw,limits=limits)
        else:z=module.run(raw,limits=limits)
        if 'answer' in z and session is not None:
            session.i,session.active,session.retained=i,instance,z['metrics'].get('retained_bits',0)
    except Exception as ex:
        code='unsupported' if isinstance(ex,Unsupported) else 'invalid' if stage=='select' else 'rejected'
        z=dict(status=code,reason=f'{type(ex).__name__}: {ex}',stage=stage,metrics=dict(ns={},forward=0))
    m=z['metrics']
    m['component']={1:'SEM6+PLANNER6',2:'COMPLEXITY6',3:'PLANNER6',4:'LONGRUN6',5:'INC6',6:'PAIR6',7:'PAIR6/RAW'}[i]
    m['previous_component']=old
    m['status']=z['status']
    if session:m['retained_bits']=session.retained
    m['total_ns']=tick()-start
    m['ns']['entry']=m['total_ns']-sum(m['ns'].values())
    return z

def run(raw,*,limits=None):return _call(raw,limits,None)
class Session:
    """Only one backend generation retained. Failed calls don't change it."""
    def __init__(self):self.i=None;self.active=None;self.retained=0
    def run(self,raw,*,limits=None):return _call(raw,limits,self)
    def cache_bits(self):return self.retained
    def solve(self,raw,**kw):return answer(self.run(raw,**kw))
def answer(z):
    if 'answer' not in z:raise Stop(z)
    return z['answer'],z['metrics'],z['attachments']
def solve(raw,**kw):return answer(run(raw,**kw))

import argparse
LIMITS=(Limit,)
MAYBE=(Inconclusive,)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input');ap.add_argument('--out');ap.add_argument('--save');ap.add_argument('--attachments')
    ap.add_argument('--metrics');ap.add_argument('--verify',nargs='+');ap.add_argument('--limits')
    opt=ap.parse_args()
    try:
        d=read(opt.input); limits=read(opt.limits) if opt.limits else None
        if opt.verify:
            if len(opt.verify)==1:
                z=read(opt.verify[0]);a,p=z['answer'],z['attachments']
                verify_service(d,a,p,z['service'],limits=limits)
                need(z['status']==('optimal' if a['plan'] else 'infeasible'),'false verdict')
            else:
                a,p=map(read,opt.verify);verify_all(d,a,p,limits=limits)
            print(blob(dict(status='verified',answer=result(a))).decode());return
        z=run(d,limits=limits);z.pop('certificate',None)
        for key,path in [('answer',opt.save),('metrics',opt.metrics),('attachments',opt.attachments)]:
            if path and key in z:save(path,z[key])
        if opt.out:save(opt.out,z)
        if 'answer' not in z:
            print(blob(z).decode());raise SystemExit(2)
        print(blob(dict(status=z['status'],answer=result(z['answer']),route=z['metrics']['route']) if opt.out or opt.save else z).decode())
    except Exception as e:
        status='limit' if isinstance(e,LIMITS) else 'inconclusive' if isinstance(e,MAYBE) else 'rejected' if opt.verify else 'invalid'
        print(blob(dict(status=status,reason=str(e))).decode());raise SystemExit(2)
if __name__=='__main__':main()
