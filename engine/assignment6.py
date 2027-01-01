"""Rebind PAIR6 to ordinary DEFAULT5 full-ledger request forms."""
import planner6 as P
import pair6 as M
from core5.uc_contract import need,fields,blob
def target(raw):
    src,rule,r=P.unpack(raw)
    need(src['domain']=='paths' and not P.special(src,r),'ordinary single-shot')
    need('histories' not in r and 'originals' not in r,'not a ranking contract')
    d=dict(src)
    d.pop('domain')
    d.pop('tree',None)
    if d.get('B') is None:d.pop('B',None)
    req=dict(queries=[dict(y=[],ban=v) for v in [None]+d['bans']],recover='all',ledger='full')
    return dict(problem=d,request=req),r

def accepts(raw):
    try:return M.accepts(target(raw)[0])
    except Exception:return False

def envelope(raw,a,p,service,limits):
    lim,c=P.W.split(limits)
    b=dict(input=P.size(raw),answer=P.size(a),proof=P.size(p),service=P.size(service))
    b['total']=sum(b.values())
    P.Meter(lim).check('bits',b['total'])
    for k in ('proof_bits','packet_bits'):P.W.before(c[k],k,b['proof'])
    b.update(packet=b['proof'],transmitted=b['total'],needs_base=False,
        archive=P.size(a['archive']),ledger=P.size(a['audit']))
    return b

def verify_all(raw,a,p,*,limits=None,service=None):
    fields(p,'format input inner')
    need(p['format']=='PAIR6/RAW' and p['input']==P.digest(raw),'raw binding')
    y,r=target(raw)
    M.verify_all(y,a,p['inner'],limits=limits)
    svc=P.serve(a,r,lambda k:None,raw=raw)
    envelope(raw,a,p,svc,limits)
    need(service is None or blob(svc)==blob(service),'incorrect service')
    return True

def run(raw,*,limits=None):
    start=P.tick()
    y,r=target(raw)
    z=M.run(y,limits)
    m=z['metrics']
    if 'answer' not in z:return z
    stage='service'
    try:
        a=z['answer'];svc=P.serve(a,r,lambda k:None,raw=raw)
        p=dict(format='PAIR6/RAW',input=P.digest(raw),inner=z['attachments'])
        stage='verify'
        m['bits']=envelope(raw,a,p,svc,limits)
        verify_all(raw,a,p,limits=limits,service=svc)
        z.update(attachments=p,certificate=p,service=svc)
    except Exception as e:
        status='limit' if isinstance(e,P.LIMITS) else 'invalid' if stage=='service' else 'rejected'
        z=dict(status=status,metrics=m,reason=str(e),stage=stage)
    m['ns']['rebind']=P.tick()-start-sum(m['ns'].values())
    m['total_ns']=sum(m['ns'].values())
    return z
class Session:
    def run(self,raw,*,limits=None):
        z=run(raw,limits=limits)
        if 'answer' in z:z['packet']=z['attachments']
        return z
