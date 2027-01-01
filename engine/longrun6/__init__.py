"""LONGRUN6 service. Only run/solve imports the forward solver."""
from .wire import *
from .review import check,verify_all,verify_service,receive
verify=verify_all
def run(raw,*,limits=None):
    t=time.perf_counter_ns()
    ns=dict(probe=0,fallback=0,cache=0,patch=0)
    m=dict(ns=ns,route='longrun6',attempts=['longrun6'],forward=0,cache=dict(hits=0,retained=0))
    stage='read'
    try:
        M=Budget(limits);C=Contract(raw,M)
        u=time.perf_counter_ns()
        ns['read']=u-t;stage='select'
        m['selection']=dict(locked=sorted(C.lock),atoms=C.cells,copies=C.R)
        from .construct import produce
        ns['selection']=time.perf_counter_ns()-u
        m['forward']=1;stage='solve'
        a,p=produce(C,ns,m)
        stage='service'
        service=serve(C,a,ns)
        u=time.perf_counter_ns();stage='encode'
        b=dict(input=bits(raw),answer=bits(a),proof=bits(p),service=bits(service))
        b['total']=sum(b.values())
        b.update(archive=bits(a['archive']),ledger=bits(a['audit']),packet=b['proof'],transmitted=b['total'],
                 cache_before=0,cache_after=0,needs_base=False,front=bits(p['front']))
        m['bits']=b
        for k,v in [('bits','total'),('packet_bits','packet'),('proof_bits','proof')]:M.cap(k,b[v])
        ns['encode']=time.perf_counter_ns()-u;stage='verify';u=time.perf_counter_ns()
        m['review']=check(raw,a,p,limits=limits,service=service)
        ns['verify']=time.perf_counter_ns()-u
        out=dict(status='optimal' if a['plan'] else 'infeasible',answer=a,attachments=p,certificate=p,service=service)
    except Exception as e:
        z='limit' if isinstance(e,(Limit,schema.Limit,MemoryError,RecursionError)) else (
            'unsupported' if isinstance(e,(Unsupported,schema.Unsupported)) else 'inconclusive' if isinstance(e,Inconclusive)
            else 'invalid' if stage in ('read','service') or str(e)=='unknown history' else 'rejected')
        out=dict(status=z,reason=f'{type(e).__name__}: {e}',stage=stage)
    if 'M' in locals():m.update(M.report())
    m['total_ns']=time.perf_counter_ns()-t;ns['other']=m['total_ns']-sum(ns.values())
    m['status']=out['status'];out['metrics']=m
    return out
class Stop(Exception):
    def __init__(self,z):self.out=z;super().__init__(z.get('reason',z['status']))
def solve(raw,**kw):
    z=run(raw,**kw)
    if 'answer' not in z:raise Stop(z)
    return z['answer'],z['metrics'],z['attachments']
class Session:
    def cache_bits(self):return 0
    def run(self,raw,*,limits=None):
        t=time.perf_counter_ns();z=run(raw,limits=limits)
        if 'answer' in z:z['packet']=z['attachments']
        m=z['metrics'];u=time.perf_counter_ns()-t
        m['ns']['session_admin']=u-m['total_ns'];m['total_ns']=u;m['retained_bits']=0
        return z
    def solve(self,raw,**kw):return solve(raw,**kw)
