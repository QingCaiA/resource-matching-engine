"""Subset suffix solver and independent prefix checker adapted from holdout/pair.py."""
import json
from fractions import Fraction
from math import factorial
from hashlib import sha256
from time import perf_counter_ns as tick
from core5.uc_contract import blob,need,fields,result,validate_input
from core5.protocol import Limit,Meter,Rejected,Unsupported
from proof6 import split,before

def dig(x):return sha256(blob(x)).hexdigest()
def bits(x):return 8*len(blob(x))
def exact(t):
    need(type(t) in (int,str),"PAIR6 grammar or witness")
    f=Fraction(t);need(f.denominator==1,"PAIR6 grammar or witness")
    return int(f)
class Instance:
    def __init__(self,raw):
        d=raw['problem'];validate_input(dict(d,domain='paths')); b=d['bans']; n=len(d['demands'])
        need(set(raw)=={'problem','request'} and 3<=n<=12,"PAIR6 grammar or witness")
        need(set(d)<={'bans','demands','arcs','eligible','pools','H','rule','limits','must'} and d.get('must',[])==[],"PAIR6 grammar or witness")
        need(type(b)==list and len(b) in (0,2) and len(set(b))==len(b) and all(type(x)==str and x for x in b),"PAIR6 grammar or witness")
        need(blob(raw['request'])==blob(dict(queries=[dict(y=[],ban=z) for z in [None]+b],recover='all',ledger='full')),"PAIR6 grammar or witness")
        states=d['rule']['layers'][0];h=max(len(b),1)
        need(blob(d['rule'])==blob(dict(initial=list(range(h)),layers=[states])),"PAIR6 grammar or witness")
        need([s['ban'] for s in states]==(b or [None]) and d['H']==h and type(d['H'])==int,"PAIR6 grammar or witness")
        self.obs=[s['obs'] for s in states]; self.blind=len(set(self.obs))<h
        for s in states:
            need(type(s['obs'])==str and s['obs'] and blob(s)==blob(dict(obs=s['obs'],ban=s['ban'],edges=[dict(to=0)])),"PAIR6 grammar or witness")
        ports=sum(d['demands'],[]);need(len(set(ports))==len(ports)==2*n and all(type(x)==str and x for x in ports),"PAIR6 grammar or witness")
        idx={tuple(p):i for i,p in enumerate(d['demands']) if len(p)==2};need(len(idx)==n,"PAIR6 grammar or witness")
        need(len(d['pools'])==1 and type(d['pools'])==dict,"PAIR6 grammar or witness")
        self.pool,self.cap=next(iter(d['pools'].items()))
        need(type(self.cap)==int and self.cap>=n and type(self.pool)==str and self.pool,"PAIR6 grammar or witness")
        self.lock=set()
        for L in d.get('limits',[]):
            i=L[0][0];need(type(i)==int and 0<=i<n and blob(L)==blob([[i],1]),"PAIR6 grammar or witness");self.lock.add(i)
        channels=sorted({e['channel'] for e in d['arcs']}); need(len(channels)==n,"PAIR6 grammar or witness")
        self.E=E=[[None]*n for _ in range(n)];ids=set();jobs=set()
        self.C=[[0]*n for _ in range(n)];self.W=[[0]*n for _ in range(n)]
        for e in d['arcs']:
            need(set(e)<={'src','dst','channel','id','cost','weight','tasks','cool','fail'} and e.get('cool',[])==[],"PAIR6 grammar or witness")
            i=idx[e['src'],e['dst']];j=channels.index(e['channel'])
            task,=e['tasks'];need(type(e['tasks'])==list and task not in jobs and e['id'] not in ids,"PAIR6 grammar or witness")
            need(all(type(v)==str and v for v in (task,e['id'],e['channel'])),"PAIR6 grammar or witness")
            jobs.add(task);ids.add(e['id']);need(d['eligible'][task]==[self.pool],"PAIR6 grammar or witness")
            need(E[i][j] is None,"PAIR6 grammar or witness");E[i][j]=e
            c=exact(e['cost']);w=exact(e['weight']);need(abs(c)<=10**6 and w>0,"PAIR6 grammar or witness")
            self.C[i][j]=c;self.W[i][j]=w
            if i==0 and b:need(e['fail'] in [[b[0]],[b[1]]],"PAIR6 grammar or witness")
            else:need(e.get('fail',[])==[],"PAIR6 grammar or witness")
        need(len(ids)==n*n and set(d['eligible'])==jobs,"PAIR6 grammar or witness")
        self.G=[[j for j,e in enumerate(E[0]) if t not in e.get('fail',[])] for t in b or [None]]
        need(all(self.G),"PAIR6 grammar or witness");self.n=n;self.h=h;self.b=b;self.full=(1<<n)-1

def forward(I):
    n=I.n; F=I.full; C=I.C; W=I.W
    I.m('states',F);I.m('steps',n*(1<<(n-1))+n)
    m=[1]*F;c=[0]*F
    for S in range(1,F):
        i=n-S.bit_count();t=S;v=10**16;u=0
        while t:
            bit=t&-t;t-=bit;j=bit.bit_length()-1;T=S-bit
            u+=W[i][j]*m[T];v=min(v,C[i][j]+c[T])
        m[S]=u;c[S]=v
    z=[(sum(W[0][j]*m[F^(1<<j)] for j in g),min(C[0][j]+c[F^(1<<j)] for j in g)) for g in I.G]
    return z,c
Cap=Limit
def paired(I,z,c,stats):
    if I.blind:return None
    F=I.full; C=I.C
    def opts(S,k,i):
        I.m('trials',I.n)
        target=z[k][1] if not i else c[S]
        return [j for j in (I.G[k] if not i else range(I.n)) if S>>j&1 and C[i][j]+c[S^(1<<j)]==target]
    dead=set()
    def visit(A,B,left):
        i=I.n-A.bit_count()
        if not A:return [[],[]]
        key=A,B,left
        if key in dead:return
        I.m('states')
        if len(dead)>=200000:raise Cap('pair states')
        X=opts(A,0,i);Y=opts(B,1,i) if I.h==2 else X
        for j in X:
            for k in Y:
                I.m('joins')
                if j!=k and (not left or i in I.lock or I.h==1):continue
                r=visit(A^(1<<j),B^(1<<k),left-(j!=k))
                if r is not None:return [[j]+r[0],[k]+r[1]]
        dead.add(key)
    r=visit(F,F,I.cap-I.n)
    stats['dead']=len(dead)
    return None if r is None else r[:I.h]

def answer(I,z,T):
    total=(sum(u for u,v in z),min(v for u,v in z))
    audit=[dict(y=[],ban=t,mass=str(u),cost=str(v)) for t,(u,v) in zip([None]+I.b,[total]+z)]
    p=None;arc=[];rows=[];assign={}
    if T:
        for k,perm in enumerate(T):
            edges=[I.E[i][j] for i,j in enumerate(perm)]
            arc.append([[e['id']] for e in edges])
            jobs=sorted(e['tasks'][0] for e in edges);assign.update({s:I.pool for s in jobs})
            rows.append(dict(fail=edges[0].get('fail',[]),cool=[],cost=str(z[k][1]),x=str(z[k][0]),tasks=jobs))
        p=dict(assignment=assign,rows=rows,bans=I.b,policy=dict(days=1,nodes=[{o:[k,-1] for k,o in enumerate(I.obs)}]),value=str(max(v for u,v in z)))
    return dict(n=factorial(I.n),archive=arc,audit=audit,plan=p)
def service(a):
    p=a['plan'];qs=[]
    for col in a['audit']:
        k=None if not p else min((int(r['cost']),i) for i,r in enumerate(p['rows']) if col['ban'] not in r['fail'])[1]
        qs.append([col['mass'],col['cost'],k])
    return dict(recover=a['archive'],queries=qs)

def prefix(I):
    Z=[];P=[]
    for allowed in I.G:
        I.m('states',I.full+1)
        m=[0]*(I.full+1);m[0]=1;c=[10**16]*(I.full+1);c[0]=0
        for S in range(I.full):
            if m[S]==0:continue
            I.m('steps',I.n-S.bit_count() if S else len(allowed))
            i=S.bit_count()
            for j in (range(I.n) if S else allowed):
                T=S|(1<<j)
                if T==S:continue
                m[T]+=m[S]*I.W[i][j];c[T]=min(c[T],c[S]+I.C[i][j])
        Z.append((m[-1],c[-1]));P.append(c)
    return Z,P
def obstruction(I,P):
    need(I.h==2,"PAIR6 grammar or witness")
    if I.blind:return 'same-observation'
    Q=[(I.full,I.full,0)];seen=set(Q)
    for A,B,u in Q:
        I.m('states')
        need(A,"PAIR6 grammar or witness")
        i=A.bit_count()-1
        def incoming(S,k):
            I.m('trials',I.n)
            return [(j,S^(1<<j)) for j in range(I.n) if S>>j&1 and P[k][S]==P[k][S^(1<<j)]+I.C[i][j] and (i or j in I.G[k])]
        for j,X in incoming(A,0):
            for k,Y in incoming(B,1):
                I.m('joins')
                v=u+(j!=k)
                if (i in I.lock and j!=k) or v>I.cap-I.n:continue
                q=X,Y,v
                if q not in seen:
                    if len(seen)>=200000:raise Cap('closure')
                    Q.append(q);seen.add(q)
    return [list(t) for t in Q]

def validate(x,a,s,I,proof):
    z,P=prefix(I); p=a['plan']
    fields(a,'n archive audit plan')
    need(type(a['n'])==int and a['n']==factorial(I.n),"PAIR6 grammar or witness")
    need(len(a['audit'])==len(I.b)+1,"PAIR6 grammar or witness")
    expected=[(sum(u for u,v in z),min(v for u,v in z))]+(z if I.b else [])
    for col,b,(m,c) in zip(a['audit'],[None]+I.b,expected):
        need(col==dict(ban=b,y=[],cost=str(c),mass=str(m)),"PAIR6 grammar or witness")
    need(a['archive']==s['recover'] and len(s['queries'])==len(expected),"PAIR6 grammar or witness")
    if p is None:
        need(a['archive']==[],"PAIR6 grammar or witness")
        reason=obstruction(I,P)
    else:
        reason=None
        fields(p,'bans policy value assignment rows')
        need(p['bans']==I.b and not I.blind and len(a['archive'])==len(p['rows'])==I.h,"PAIR6 grammar or witness")
        need(p['policy']['days']==1 and p['value']==str(max(v for u,v in z)),"PAIR6 grammar or witness")
        jobs=set();aliases={}
        for k,(arc,r) in enumerate(zip(a['archive'],p['rows'])):
            fields(r,'tasks x fail cool cost')
            need(len(arc)==I.n,"PAIR6 grammar or witness")
            edges=[next(e for e in row if [e['id']]==item) for row,item in zip(I.E,arc)]
            need(len({e['channel'] for e in edges})==I.n,"PAIR6 grammar or witness")
            tasks={e['tasks'][0] for e in edges};jobs|=tasks
            need(type(r['tasks'])==list and len(r['tasks'])==I.n and set(r['tasks'])==tasks and r['cool']==[],"PAIR6 grammar or witness")
            need(r['fail']==edges[0].get('fail',[]),"PAIR6 grammar or witness")
            u,=[i for i,b in enumerate(I.b or [None]) if b not in r['fail']]
            need(r['x']==str(z[u][0]) and r['cost']==str(z[u][1])==str(sum(exact(e['cost']) for e in edges)),"PAIR6 grammar or witness")
            need(p['policy']['nodes'][0][I.obs[u]][0]==k,"PAIR6 grammar or witness");aliases[u]=k
        need(len(aliases)==I.h and p['assignment']=={t:I.pool for t in jobs} and len(jobs)<=I.cap,"PAIR6 grammar or witness")
        expected_policy=dict(days=1,nodes=[{I.obs[u]:[k,-1] for u,k in aliases.items()}])
        need(blob(p['policy'])==blob(expected_policy),'public execution')
        for i in I.lock:need(all(arc[i]==a['archive'][0][i] for arc in a['archive']),"PAIR6 grammar or witness")
    for q,b,(u,v) in zip(s['queries'],[None]+I.b,expected):
        j=None if p is None else min((exact(r['cost']),i) for i,r in enumerate(p['rows']) if b not in r['fail'])[1]
        need(blob(q)==blob([str(u),str(v),j]),"PAIR6 grammar or witness")
    need(blob(proof)==blob(dict(format='PAIR6',source=dig(x),answer=dig(a),cut=reason)),"PAIR6 grammar or witness")
    need(blob(s)==blob(service(a)),"PAIR6 grammar or witness")
    return True


def accepts(raw):
    try:
        d=raw['problem'];n=len(d['demands'])
        if not (3<=n<=12 and len(d['arcs'])==n*n and d.get('H') in (1,2)):return False
        Instance(raw)
        return True
    except Exception:return False


def prepare(raw,limits):
    common,caps=split(limits);meter=Meter(common)
    meter.check('bits',bits(raw))
    try:I=Instance(raw)
    except Exception as e:raise Unsupported('outside PAIR6 grammar') from e
    I.m=meter
    meter.peak('arity',I.h);meter.peak('columns',1+len(I.b));meter.peak('days',1)
    meter.peak('width',I.n)
    return I,caps


def bound(raw,a,p,s,I,caps):
    sizes=dict(input=bits(raw),answer=bits(a),proof=bits(p),service=bits(s))
    sizes['total']=sum(sizes.values())
    sizes.update(packet=sizes['proof'],transmitted=sizes['total'],needs_base=False,archive=bits(a['archive']),ledger=bits(a['audit']))
    before(min(64000000,caps['proof_bits']),'proof_bits',sizes['proof'])
    before(caps['packet_bits'],'packet_bits',sizes['packet'])
    I.m.check('bits',sizes['total'])
    before(128000000,'total_bits',sizes['total'])
    return sizes


def cold(raw,a,p,limits=None,receipt=None):
    try:
        I,caps=prepare(raw,limits)
        need(type(p)==dict and p.get('format')=='PAIR6','format')
        need(p.get('source')==dig(raw) and p.get('answer')==dig(a),'input or answer binding')
        s=service(a) if receipt is None else receipt
        sizes=bound(raw,a,p,s,I,caps)
        validate(raw,a,s,I,p)
        return dict(ok=True,counts=dict(I.m.c)),sizes
    except (Limit,MemoryError,RecursionError,OverflowError) as e:raise Limit(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e


def verify_all(raw,a,p,*,limits=None,service=None):return cold(raw,a,p,limits,service)[0]['ok']
def verify_service(raw,a,p,service,*,limits=None):
    if type(service)!=dict:raise Rejected('missing service')
    return verify_all(raw,a,p,limits=limits,service=service)
verify=verify_all


def run(raw,limits=None):
    start=last=tick();ns={};stats={};stage='input'
    m=dict(route='pair6',ns=ns,forward=0,stats=stats,retained_bits=0,attempts=[])
    def mark(key):
        nonlocal last
        t=tick();ns[key]=t-last;last=t
    try:
        I,caps=prepare(raw,limits);mark('compile')
        stage='select'
        m['planner']=dict(selected='pair6',price='optimal suffix',proof='prefix closure',steps=1+I.n*I.n,
                          n=I.n,subsets=1<<I.n,locks=len(I.lock),blind=I.blind)
        before(caps['plan_steps'],'plan_steps',m['planner']['steps'])
        low=bits(dict(format='PAIR6',source='0'*64,answer='0'*64,cut=[]))
        before(caps['proof_bits'],'proof_bits',low);before(caps['packet_bits'],'packet_bits',low)
        mark('selection')
        stage='solve';m['forward']=1;m['attempts']=['pair6']
        z,c=forward(I);mark('ledger')
        T=paired(I,z,c,stats);mark('joint')
        a=answer(I,z,T);mark('restore')
        stage='issue'
        cut=None if T else 'same-observation' if I.blind else obstruction(I,prefix(I)[1])
        p=dict(format='PAIR6',source=dig(raw),answer=dig(a),cut=cut);mark('proof')
        s=json.loads(blob(service(a)));mark('queries_recover')
        stage='verify'
        m['review'],m['bits']=cold(raw,a,p,limits,s)
        mark('verify')
        m['answer']=result(a)
        out=dict(status='optimal' if T else 'infeasible',answer=a,service=s,attachments=p,certificate=p)
    except Exception as e:
        status='limit' if isinstance(e,(Limit,MemoryError,OverflowError,RecursionError)) else 'unsupported' if isinstance(e,Unsupported) else 'invalid' if stage=='input' else 'rejected'
        out=dict(status=status,reason=f'{type(e).__name__}: {e}',stage=stage)
        mark('stop_'+stage)
    if 'I' in locals():m['counts']=dict(I.m.c)
    out['metrics']=m;m['status']=out['status']
    mark('account');m['total_ns']=last-start
    return out


class Session:
    def cache_bits(self):return 0
    def run(self,raw,limits=None):
        out=run(raw,limits=limits)
        if 'attachments' in out:out['packet']=out['attachments']
        return out

