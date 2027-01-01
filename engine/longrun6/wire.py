from .contract import *
def recover(archive,j):
    need(nat(j)<len(archive),'row number')
    return [list(v) for v in archive[j]]
def column(hist,y,ban):
    S=[z for z in hist if ban not in z['fail'] and not set(y).intersection(z['cool'])]
    return str(sum((num(z['mass']) for z in S),Q(0))),str(min(num(z['cost']) for z in S)) if S else None
def query(a,y=(),ban=None,*,index=None):
    Y=names(list(y));audit=a['audit']
    if type(audit) is list:
        z=next((v for v in audit if set(v['y'])==Y and v['ban']==ban),None)
        need(z is not None,'unknown original history or ban');w,c=z['mass'],z['cost']
    else:
        need((not Y or any(Y==set(z['cool']) for z in audit['groups'])) and
             (ban is None or ban in audit['bans']),'unknown history or ban')
        w,c=column(audit['groups'],Y,ban)
    if not a['plan'] or c is None:return w,c,None
    for j,r in enumerate(a['plan']['rows']):
        if ban not in r['fail'] and Y.isdisjoint(r['cool']) and num(r['cost'])==num(c):return w,c,j
    raise Rejected('no witness')
def serve(C,a,ns=None):
    t=time.perf_counter_ns()
    q=[list(query(a,z.get('y',[]),z.get('ban'))) for z in C.Q]
    u=time.perf_counter_ns()
    ids=range(len(a['archive'])) if C.rec=='all' else C.rec
    v=[recover(a['archive'],i) for i in ids] if a['archive'] else []
    if ns is not None:ns.update(queries=u-t,recoveries=time.perf_counter_ns()-u)
    return dict(queries=q,recover=v)
def attach(C,a,f):
    return dict(format='LONGRUN6/1',input=digest(C.raw),answer=digest(a),front=f)
def finish(C,n,ledger,plan,archive,summary):
    a=dict(n=n,audit=ledger,plan=plan,archive=archive)
    if C.minimum:
        feasible=[v for v in summary if v['result'] is not None]
        a['memory']=dict(profiles=summary,least_feasible=min((prod(v['sizes']) for v in feasible),default=None),
                         least_optimal=None if not plan else prod(plan['policy']['port']['sizes']))
    return a
