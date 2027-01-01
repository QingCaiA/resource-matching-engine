"""COMPLEXITY6. Fifth-round API plus a local quote and a reversible compiler."""
import sys,json
from pathlib import Path
from time import perf_counter_ns as tick
sys.path.insert(0,str(Path(__file__).resolve().parent))
import c6base as E
from privatecheck6 import audit
from predict6 import Prepared
from c6base import (read,save,blob,query,step,ask,result,recover,need,size,digest,
                   Rejected,Limit,Unsupported,Inconclusive,Stop)
from control5.checker import verify_all as cold
from core5.warm import footprint
sys.path.pop(0)

def compile_request(raw,*,limits=None):return Prepared(raw,limits)
def _serve(a,r,clock,index,raw,report=None):
    # Query the compiled static index. Rank queries have the source's own order.
    basic={k:v for k,v in r.items() if k not in ('histories','originals')}
    reply=E.serve(a,basic,clock,index,raw)
    if 'histories' in r or 'originals' in r:
        src=dict(raw['problem'],domain='paths')
        bound=a if type(a['audit']) is list else {k:v for k,v in a.items() if k!='audit'}
        idx=E.HistoryIndex(src,bound)
        clock('history_rebuild')
        reply['histories']=[idx.from_ids(**q) if 'ids' in q else idx.query(**q) for q in r.get('histories',[])]
        clock('history_points')
        reply['originals']=[idx.restore(j) for j in r.get('originals',[])]
        clock('history_unrank')
        if report is not None:report['raw_history']=idx.metrics
    return reply
def status(e,stage):
    if isinstance(e,E.LIMITS):return 'limit'
    if isinstance(e,E.UNSUPPORTED):return 'unsupported'
    if isinstance(e,E.MAYBE):return 'inconclusive'
    return 'invalid' if stage in ('read','service') else 'rejected'

def predict(raw,*,limits=None):
    t=tick()
    try:
        E.Meter(limits).check('bits',size(raw))
        src,rule,r=reading=E.unpack(raw)
        if not E.special(dict(src,rule=rule),r):
            q=dict(status='ready',route='DEFAULT5',domain=src['domain'],charged=0)
        else:q=Prepared(raw,limits,reading=reading).quote
    except Exception as e:q=dict(status=status(e,'read'),reason=str(e))
    q['total_ns']=tick()-t
    return q

def check(raw,a,p,*,limits=None):
    t=tick()
    try:
        if p.get('format')!='COMPLEXITY6':
            return E.check(raw,a,p,limits=limits)
        E.Meter(limits).check('bits',sum(map(size,(raw,a,p))))
        E.fields(p,'format input answer front path proof')
        need(p['input']==digest(raw) and p['answer']==digest(a),'binding')
        need(type(p['front'])==dict,'missing front')
        c=Prepared(raw,limits,front=p['front'])
        need(p['path']==digest(c.path),'different compiled instance')
        E.hz.caps(c.path,E.hz.Meter())
        audit_work=audit(c)
        y=c.to_path(a)
        need(blob(c.to_source(y))==blob(a),'noncanonical source')
        u=tick();detail={}
        need(p['proof']['front'] is None and cold(E.obligation(c.path,c.r),y,p['proof'],
             report=detail,limits=dict(work=4000000-c.cost-audit_work)),'control')
        detail['audit_work']=audit_work
        detail['work_with_compile']=detail['used'].get('work',0)+c.cost+audit_work
        return dict(ok=True,front_reverse_ns=u-t,independent_ns=tick()-u,detail=detail)
    except E.LIMITS as e:raise Limit(str(e)) from e
    except E.MAYBE as e:raise Inconclusive(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def verify_all(raw,a,p,*,limits=None,service=None):
    check(raw,a,p,limits=limits)
    if service is not None:
        try:
            E.Meter(limits).check('bits',sum(map(size,(raw,a,p,service))))
            expected=_serve(a,E.unpack(raw)[2],lambda k:None,None,raw)
            need(blob(service)==blob(expected),'wrong receipt')
        except E.LIMITS as e:raise Limit(str(e)) from e
        except Exception as e:raise Rejected(str(e)) from e
    return True
verify=verify_all
def verify_service(raw,a,p,service,*,limits=None):
    if type(service)!=dict:raise Rejected('receipt')
    return verify_all(raw,a,p,limits=limits,service=service)
def receive(raw,a,packet,base=None,*,limits=None):
    try:p=E.apply_delta(base,packet) if 'edit' in packet else packet
    except E.LIMITS as e:raise Limit(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e
    return verify_all(raw,a,p,limits=limits)

def _run(raw,limits=None,cache=None):
    t=last=tick();ns={};stage='read';mon=None
    m=dict(ns=ns,attempts=[],forward=0,retained_bits=0,service_rebuilds=0)
    def clock(k):
        nonlocal last
        v=tick();ns[k]=ns.get(k,0)+v-last;last=v
    try:
        outer=E.Meter(limits);outer.check('bits',size(raw))
        src,rule,r=reading=E.unpack(raw)
        if not E.special(dict(src,rule=rule),r):
            mark=tick();z=E._run(raw,limits=limits,cache=cache)
            z['metrics']['ns']['gate6']=mark-t
            z['metrics']['total_ns']=tick()-t
            return z
        from control5.default import build
        m.update(domain=src['domain'],obligations=r,limits=outer.limits,route='period')
        clock('gate6');stage='compile'
        c=Prepared(raw,limits,reading=reading);m['quote']=c.quote;d=c.path
        clock('compile_predict')
        stage='select'
        _,_,mode,P,full,mon=E.cw.protocol(E.obligation(d,r))
        E.cw.project(d,mode)
        mon.pay(c.cost)
        m['registers']=P.info() if P else None
        clock('selection');stage='solve';m['attempts'].append('period');m['forward']=1
        a,q,m['stats'],idx=build(d,mode,P,full,mon,clock,r.get('queries'))
        stage='restore'
        orig=c.to_source(a)
        clock('front_restore')
        p=dict(format='COMPLEXITY6',input=digest(raw),answer=digest(orig),front=c.front,path=digest(d),proof=q)
        a,p=json.loads(blob(orig)),json.loads(blob(p));clock('encode')
        stage='verify';m['review']=check(raw,a,p,limits=limits)
        clock('verify');stage='service'
        m['service_rebuilds']=int('histories' in r or 'originals' in r)
        svc=_serve(a,r,clock,idx,raw,m)
        b=dict(input=size(raw),target=size(d),front=size(c.front),answer=size(a),proof=size(p),
               core=size(q),archive=size(a['archive']),ledger=size(a['audit']),service=size(svc))
        b['total']=sum(b[k] for k in ('input','answer','proof','service'))
        outer.check('bits',b['total'])
        m.update(bits=b,answer=result(a));clock('measure')
        out=dict(status='optimal' if a['plan'] is not None else 'infeasible',answer=a,
                 attachments=p,certificate=p,service=svc)
    except Exception as e:
        clock('stop_'+stage)
        out=dict(status=status(e,stage),stage=stage,reason=f'{type(e).__name__}: {e}')
    if mon:m['meter6']=mon.report()
    m['status']=out['status'];out['metrics']=m;clock('account');m['total_ns']=last-t
    return out

def run(raw,*,limits=None):return _run(raw,limits)
def solve(raw,**kw):
    z=run(raw,**kw)
    if 'answer' not in z:raise Stop(z)
    return z['answer'],z['metrics'],z['attachments']

class Session(E.Session):
    def run(self,raw,*,limits=None):
        start=tick();fresh={}
        z=_run(raw,limits,(self._menus,fresh))
        m=z['metrics'];times=m['ns']
        if 'answer' in z:
            p=z['attachments'];t=tick()
            candidate=E.delta(self._base,p) if self._base is not None else None
            packet=E.transmit(p,candidate);z['packet']=packet
            times['patch']=tick()-t;t=tick()
            if packet is candidate:need(blob(E.apply_delta(self._base,packet))==blob(p),'patch')
            times['reconstruct']=tick()-t;t=tick()
            copy=json.loads(blob(p));retained=footprint([fresh,copy])
            b=m['bits']
            b.update(cache_before=self._bits,cache_after=retained,old_proof=size(self._base) if self._base else 0,
                patch=size(candidate) if candidate else None,packet=size(packet),needs_base=packet is candidate,
                transmitted=b['total']-b['proof']+size(packet))
            self._menus=fresh;self._base=copy;self._bits=retained;times['cache_store']=tick()-t
        m['retained_bits']=self._bits;m['total_ns']=tick()-start
        times['session_admin']=m['total_ns']-sum(times.values())
        return z

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('input');parser.add_argument('--predict',action='store_true')
    parser.add_argument('--out');parser.add_argument('--verify')
    arg=parser.parse_args()
    try:
        x=read(arg.input)
        if arg.verify:
            z=read(arg.verify)
            verify_service(x,z['answer'],z['attachments'],z['service'])
            need(z['status']==('optimal' if z['answer']['plan'] else 'infeasible'),'status')
            z={'status':'verified'}
        else:z=predict(x) if arg.predict else run(x)
    except Exception as e:z=dict(status=status(e,'verify' if arg.verify else 'read'),reason=str(e))
    z.pop('certificate',None)
    if arg.out:save(arg.out,z)
    else:print(blob(z).decode())
    if z['status'] not in ('optimal','infeasible','verified','ready'):raise SystemExit(2)
