"""PLANNER6. One original JSON object; no solver, oracle, expected value or proof hints."""
import sys,json,argparse
from pathlib import Path
from time import perf_counter_ns as tick
from fractions import Fraction as Q
from hashlib import sha256
from collections import defaultdict
from math import prod
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from core5.uc_contract import read,save,result,blob,need,fields,names,nat,validate_input
from core5.protocol import Limit,Rejected,Unsupported,Inconclusive,Meter
from core5.source import schema
from core5.source.check import verify_front
from core5.source.codec import translate,raw_leaf
from core5.check import review
from core5.wire import delta,apply_delta,transmit
from profile5 import wire
from identity_default5 import wire as iw,model as im
from control5 import hz_common as hz,wire as cw
from control5.history_index import HistoryIndex,HistoryLimit
from conflict5 import wire as graph
import proof6 as W
from admission6 import canonical_chain
# Keep sibling modules accessible to deferred imports when loaded by path.
digest=lambda x:sha256(blob(x)).hexdigest()
size=lambda x:8*len(blob(x))
LIMITS=(Limit,MemoryError,RecursionError,OverflowError,wire.Limit,hz.Limit,iw.Limit,graph.Limit,HistoryLimit)
UNSUPPORTED=(Unsupported,schema.Unsupported,wire.Unsupported,hz.Unsupported,iw.Unsupported,graph.Unsupported)
MAYBE=(Inconclusive,wire.Undecided,iw.Undecided)

def unpack(raw):
    need(type(raw)==dict,'business object')
    if 'problem' in raw:
        fields(raw,'problem','request')
        d=raw['problem']; r=raw.get('request',{})
    else:d=raw;r={}
    need(type(d)==type(r)==dict,'request or problem')
    if not r.keys()<=set('mode memory ledger full queries recover histories originals'.split()):raise Unsupported('output obligation')
    if 'full' in r:
        need(type(r['full'])==bool,'full ledger')
        ledger='full' if r['full'] else 'index'
        need(r.get('ledger',ledger)==ledger,'ledger conflict')
        r=dict(r,ledger=ledger)
    mode=r.get('mode','finite'); mem=r.get('memory')
    if 'ledger' not in r and (mode!='finite' or mem is not None):r=dict(r,ledger='index')
    if mode not in ('finite','repeat','period','mean','total') or r.get('ledger','full') not in ('full','index'):
        raise Unsupported('objective or ledger')
    if mem is not None:cw.parse(mem)
    if mem is None and mode in ('mean','total'):raise Unsupported('bounded registers required')
    qs=r.get('queries',[])
    need(type(qs)==list,'queries')
    for z in qs:
        fields(z,'','y ban');names(z.get('y',[]))
        need(z.get('ban') is None or type(z['ban'])==str,'ban')
    r=dict(r,queries=[dict(y=q.get('y',[]),ban=q.get('ban')) for q in qs])
    if 'histories' in r or 'originals' in r:
        if 'arcs' not in d:raise Unsupported('original history rank requires path data')
        need(type(r.get('histories',[]))==type(r.get('originals',[]))==list,'history lists')
        for z in r.get('histories',[]):
            fields(z,'','ids ban' if 'ids' in z else 'y ban rank')
            if 'y' in z:names(z['y'])
        for j in r.get('originals',[]):nat(j)
    ids=r.get('recover','all')
    need(ids=='all' or type(ids)==list and all(nat(i)>=0 for i in ids),'recover')
    if len(qs)>100000 or len(ids)>100000: raise Limit('services')
    tag=d.get('domain')
    if tag=='conflict-1':
        if mode!='finite' or mem is not None or r.get('ledger')=='index':raise Unsupported('one-shot conflict input')
        d,_=graph.convert(d);tag='paths'
    elif d.get('kind')=='pivot-v1':
        d=wire.translate(d);tag='paths'
    elif 'domain' not in d:
        kinds=[kind for key,kind in [('leaves','mixed'),('teams','schedule'),('arcs','paths')] if key in d]
        if 'blocks' in d and type(d['blocks'])==list and d['blocks']:
            kinds.extend(kind for key,kind in [('edges','matching'),('options','options')]
                         if all(type(b)==dict and key in b for b in d['blocks']))
        if len(kinds)!=1:raise Unsupported('unknown or ambiguous source')
        tag=kinds[0];d=dict(d,domain=tag)
    if tag not in ('paths','matching','schedule','options','mixed'):raise Unsupported('domain')
    if 'rule' not in d:raise Unsupported('explicit observation rule required')
    # Adapt only the terminal pointers when checking the source grammar.
    src=d
    if mode!='finite':
        layers=d['rule']['layers']
        for z in layers[-1]:
            for e in z['edges']:need(nat(e['to'])<len(layers[0]),'wrap')
        last=[dict(z,edges=[dict(e,to=0) for e in z['edges']]) for z in layers[-1]]
        src=dict(d,rule=dict(d['rule'],layers=layers[:-1]+[last]))
    schema.parse(src)
    for q in r['queries']:need(q['ban'] is None or q['ban'] in d['bans'],'unknown ban')
    return src,d['rule'],r

def stars(src):
    # A star with one mandatory center consumes exactly one named edge.
    if src['domain'] not in ('matching','schedule','mixed'):return
    head,leaves=schema.parse(src); blocks=[]
    for k,v in leaves:
        if k=='options':blocks.append(v);continue
        if k in ('matching','schedule'):
            I=v.get('inside',v.get('staff'));edges=v.get('edges',v.get('offers'))
            if len(I)!=1 or any(I[0] not in row[1:3] for row in edges):return
            ids=[x[0] for x in edges]
        elif k=='paths':
            if any([a['src'],a['dst']]!=v['demand'] for a in v['arcs']):return
            ids=[a['id'] for a in v['arcs']]
        else:return
        opts=[]
        for x in ids:
            _,(U,F,K,T),w,c=raw_leaf(k,v,[x])
            opts.append(dict(ids=[x],cost=str(c),weight=str(w),use=sorted(U),fail=sorted(F),cool=sorted(K),tasks=sorted(T)))
        blocks.append(dict(options=opts))
    return dict(head,domain='options',blocks=blocks)

def decode(src,rule,f):
    if f.get('format')=='star5':
        fields(f,'format inner')
        s=stars(src);need(s is not None,'not stars')
        src=s;f=f['inner']
    d=verify_front(src,f)
    return src,f,dict(d,rule=rule)

def step(plan,memory,obs):
    if plan['policy'].get('format')=='LOCAL/1':return cw.step(plan,memory,obs)
    z=plan['policy']['nodes']
    need(nat(memory)<len(z) and obs in z[memory],'public observation')
    return tuple(z[memory][obs])
def recover(archive,j):
    need(nat(j)<len(archive),'row')
    return [list(x) for x in archive[j]]
def ask(plan,y=(),ban=None):
    need(ban is None or ban in plan['bans'],'unknown ban')
    valid=[(Q(r['cost']),i,Q(r['x'])) for i,r in enumerate(plan['rows'])
           if ban not in r['fail'] and not set(y).intersection(r['cool'])]
    if not valid:return '0',None,None
    price,j,_=min(valid)
    return str(sum(v[2] for v in valid)),str(price),j

def query(a,y=(),ban=None,*,index=None):
    Y=names(list(y)); audit=a['audit']
    if type(audit)==dict:
        from control5.hz_index import Index
        if index is None:index=Index(audit['static'],hz.Meter())
        w,c,_=index.lookup(Y,ban)
    else:
        col=next((z for z in audit if set(z['y'])==Y and z['ban']==ban),None)
        need(col is not None,'unknown original history')
        w,c=col['mass'],col['cost']
    if a['plan'] is None:return w,c,None
    q=ask(a['plan'],Y,ban)
    need(q[:2]==(w,c),'witness')
    return q

def special(d,r):
    return r.get('mode','finite')!='finite' or r.get('memory') is not None or r.get('ledger')=='index' or len(d['rule']['layers'])>32

def obligation(d,r):
    return dict(problem=d,request=dict(mode=r.get('mode','finite'),memory=r.get('memory'),full=r.get('ledger')!='index'))

def check(raw,a,p,*,limits=None):
    t=tick()
    try:
        limits,caps=W.split(limits)
        meter=Meter(limits)
        W.before(caps['proof_bits'],'proof_bits',size(p))
        meter.check('bits',sum(map(size,(raw,a,p))))
        src,rule,r=unpack(raw)
        p=W.unpack(p)
        fields(p,'format input answer front tree route proof')
        need((p['format']=='DEFAULT5' or (p['format']=='P6' and p['route']=='binary')) and p['input']==digest(raw) and p['answer']==digest(a),'input or answer binding')
        s,f,d=decode(src,rule,p['front'])
        need((raw.get('problem',raw).get('domain')=='conflict-1')==(p['route']=='conflict'),'source kind')
        if p['route']=='binary':
            need(not special(d,r) and p['tree'] is not None,'finite contract')
            d=dict(d,tree=p['tree']);validate_input(d)
        else:need(p['tree'] is None,'unexpected tree')
        a=translate(s,a,f,prepared=d)
        u=tick(); q=p['proof']
        if p['route']=='binary':
            need((p['format']=='P6')==(q.get('format')=='LIVE6'),'wrong proof grammar')
            detail=review(d,a,q,limits);need(detail['ok'],'reject')
        elif p['route']=='profile':
            from profile5.verify import verify
            need(not special(d,r) and verify(d,a,q),'profile or objective')
            detail=dict(duals=len(q['bounds']),count='inclusion-exclusion')
        elif p['route']=='identity':
            from identity_default5.check import review as cold
            need(not special(d,r),'objective')
            detail=cold(d,a,q,im.Budget(None))
            need(detail['ok'],'identity')
        elif p['route']=='conflict':
            from conflict5.examine import verify as examine
            need(examine(raw.get('problem',raw),a,q),'graph proof')
            detail=dict(nodes=len(q['nodes']))
        elif p['route']=='chains':
            from conflict5.chains import identify,map_answer
            need(not special(d,r),'chains require ordinary finite control')
            g,view=identify(canonical_chain(d))
            lifted=map_answer(a,view,True)
            need(blob(map_answer(lifted,view))==blob(a),'path identifiers')
            if q['format']=='block-1':
                from conflict5.blockcheck import verify_all as certified
            else:
                from conflict5.examine import verify as certified
            need(certified(g,lifted,q),'private chains')
            detail=dict(core=q['format'])
        else:
            need(p['route']=='period','route')
            from control5.checker import verify_all as cold
            detail={}
            if q.get('format')=='perm6':
                import mem6
                fields(q,'format transform inner')
                need('histories' not in r and 'originals' not in r,'original order required')
                d=mem6.check_plan(d,q['transform'])
                a=mem6.permute(a,q['transform'])
                q=q['inner']
            need(q['front'] is None and cold(obligation(d,r),a,q,report=detail),'control')
        return dict(ok=True,front_reverse_ns=u-t,independent_ns=tick()-u,detail=detail)
    except LIMITS as e:raise Limit(str(e)) from e
    except MAYBE as e:raise Inconclusive(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def verify_all(raw,a,p,*,limits=None,service=None):
    ok=check(raw,a,p,limits=limits)['ok']
    if service is not None:
        try:
            expected=serve(a,unpack(raw)[2],lambda k:None,raw=raw)
            need(blob(service)==blob(expected),'wrong service receipt')
            Meter(W.split(limits)[0]).check('bits',sum(map(size,(raw,a,p,service))))
        except LIMITS as e:raise Limit(str(e)) from e
        except Exception as e:raise Rejected(str(e)) from e
    return ok
verify=verify_all

def serve(a,r,clock,index=None,raw=None):
    if type(a['audit'])==dict and r.get('queries') and index is None:
        from control5.hz_index import Index
        index=Index(a['audit']['static'],hz.Meter())
    clock('query_index')
    answers=[list(query(a,q['y'],q['ban'],index=index)) for q in r.get('queries',[])]
    clock('queries')
    archive=a['archive'];ids=r.get('recover','all')
    out=[recover(archive,j) for j in (range(len(archive)) if ids=='all' else ids)] if archive else []
    reply=dict(queries=answers,recover=out)
    if raw and raw.get('problem',raw).get('domain')=='conflict-1':
        g=raw.get('problem',raw)
        reply['selected']=[[v for v,col in zip(g['ids'],row) if col[0]=='1@'+v] for row in out]
    clock('recoveries')
    if 'histories' in r or 'originals' in r:
        idx=HistoryIndex(dict(raw['problem'],domain='paths'),a)
        clock('history_rebuild')
        reply['histories']=[idx.from_ids(**q) if 'ids' in q else idx.query(**q) for q in r.get('histories',[])]
        clock('history_points')
        reply['originals']=[idx.restore(j) for j in r.get('originals',[])]
        clock('history_unrank')
    return reply
def verify_service(raw,a,p,service,*,limits=None):
    if type(service) is not dict:raise Rejected('missing service receipt')
    return verify_all(raw,a,p,limits=limits,service=service)

def _run(raw,*,limits=None,cache=None,base=None,hot=None):
    start=last=tick();ns={};stage='read'
    m=dict(ns=ns,attempts=[],forward=0,retained_bits=0,service_rebuilds=0)
    def clock(k):
        nonlocal last
        v=tick(); ns[k]=ns.get(k,0)+v-last;last=v
    try:
        requested=limits
        limits,caps=W.split(limits)
        meter=Meter(limits)
        meter.hot=hot
        if hot is not None:m['hot']=hot[2]
        inp=size(raw);meter.check('bits',inp)
        src,rule,r=unpack(raw)
        m.update(domain=src['domain'],obligations=r,limits=meter.limits)
        clock('input')
        stage='compile'
        W.before(caps['plan_steps'],'plan_steps',1)
        W.before(caps['proof_bits'],'proof_bits',W.policy('',None,caps,None)['lower'])
        from core5.source.build import prove
        s=stars(src)
        f=prove(s if s is not None else src)
        F=dict(format='star5',inner=f) if s is not None else f
        clock('front_proof')
        s,f,d=decode(src,rule,F)
        clock('front_compile')
        stage='select'
        import admission6 as planner
        transform=None
        plan=m['planner']=planner.start(d,r,caps)
        route='period' if special(d,r) else 'binary';tree=None;idx=None;comp=None
        g=raw.get('problem',raw)
        if g.get('domain')=='conflict-1':
            route='conflict';_,tokens=graph.convert(g);m['domain']='conflict-1'
        T=len(d['rule']['layers'])
        meter.peak('days',T) if route!='period' or limits and 'days' in limits else None
        if route=='binary' and T==1 and d['H'] in (1,2) and 'limits' in d:
            from conflict5.chains import identify
            try:
                g,view=identify(canonical_chain(d))
                plan['normalization']='CHAIN6'
                route='chains'
            except (graph.Unsupported,graph.Limit,ValueError,KeyError,TypeError,IndexError) as e:
                m['chain_skip']=str(e)
            clock('chain_recognition')
        if route=='chains':
            from conflict5.blockprobe import discover,profiles
            blocks=discover(g)
            quoted=None
            if 0<len(blocks)<=12 and 1+(1<<len(blocks))<=caps['plan_steps']:
                try:quoted=profiles(g,blocks)
                except graph.Unsupported as e:m['block_skip']=str(e)
            m['blocks_tested']=len(blocks)
            m['block_accepted']=quoted is not None
            clock('block_probe')
        if route=='binary' and d.get('limits') and len(d['bans'])==2 and not d.get('must'):
            try:
                comp=wire.compile_input(d);route='profile'
                m['recognition']=comp[-1]
            except (wire.Unsupported,wire.Limit) as e:
                m['profile_skip']=dict(kind=type(e).__name__,reason=str(e))
        clock('recognition')
        if route in ('binary','profile') and len(d['bans'])==2 and not d.get('must'):
            try:
                budget=im.Budget(None)
                _,rows=im.decode(d,budget)
                C=im.Instance(d,rows,im.discover(d,rows),budget)
                info=C.estimates()
                m['identity']=info
                active=([len({C.info[x['id']][1] for x in rows[i]}) for i in C.V]
                        if C.lex else info['quotes'])
                info['active_quotes']=active
                if len(C.V)<=4 and prod(active)*info['masks']<=512:
                    route=planner.bid(d,m,plan,comp,info)
                else:m['identity_skip']='large variable part'
            except (iw.Unsupported,iw.Limit) as e:
                m['identity_skip']=str(e)
            clock('identity_probe')
        if route=='binary':
            from core5.compile_paths import routes
            from tree6 import envelope
            from core5.solve import produce
            if cache is None:
                menus=tuple(zip(*(routes(d,*pair,meter) for pair in d['demands'])))
            else:
                from core5.warm import menus as reuse
                m['cache']=dict(hits=[],rebuilt=[])
                menus=reuse(d,meter,cache,m['cache'],clock)
            clock('route_compile')
            tree,mode,m['design']=envelope(d,menus[0],meter.limits['arity'],limits=meter.limits)
            if mode=='dag' and T==1 and m['design']['admitted_arity']<=4:
                predicted=m['design']['resource_model']['upper']
                if predicted['trials']>meter.limits['trials'] or caps['proof_bits']<64000:
                    mode='mod'
                    meter.proof_weight=8 if caps['proof_bits']<64000 else 1
                    m['design']['extra_pilot']='JOINT5 conditional directions'
            d=dict(d,tree=tree); validate_input(d)
            m['cost']=mode
        elif route=='period':
            if 'histories' not in r and 'originals' not in r:
                import mem6
                reduced,tag,m['mem6']=mem6.plan(d)
                if tag['erase'] or m['mem6']['first']:
                    original=d
                    d=reduced;transform=tag
                clock('memory_reduction')
            _,_,mode,P,full,mon=cw.protocol(obligation(d,r))
            cw.project(d,mode)
            m['registers']=P.info() if P else None
        planner.commit(plan,d,m,route,tree,F,caps,base,inp,meter)
        clock('selection')
        stage='solve';m['route']=route;m['forward']=1
        m['attempts'].append(route)
        if route=='binary':
            a,q,stats=produce(d,tree,mode,'auto',meter,clock,menus=menus)
            m['stats']=stats
            # Disjoint components, subtracted once from the enclosing stopwatch.
            ns['counterproof']=stats['counterplays_ns_within_search']
            ns['anchor_probe']=stats['probe_ns']
            ns['rank_fallback']=stats['refine_ns']
            ns['mod_proof']=stats['pilot_ns']
            ns['search']=ns.pop('search_and_issue')-ns['counterproof']-ns['anchor_probe']-ns['rank_fallback']-ns['mod_proof']
            ns['structure_ledger']=ns.pop('compile')
        elif route=='profile':
            from profile5.solver import produce
            stages={}
            a,q,m['stats']=produce(comp,stages)
            q['source']=digest(d)
            clock('profile_extra')
            ns['profile_extra']-=sum(stages.values())
            ns.update(stages)
        elif route=='identity':
            from identity_default5.solve import produce
            stages=defaultdict(int)
            a,q,m['stats']=produce(C,d,stages)
            clock('identity_extra')
            ns['identity_extra']-=sum(stages.values())
            ns.update(stages)
        elif route in ('conflict','chains'):
            if route=='chains' and quoted is not None:
                from conflict5.blockprobe import counts,answer
                best,alpha,distance,pair=quoted
                census=counts(g,blocks)
                clock('block_ledger')
                a=answer(g,blocks,census,alpha,distance,pair)
                clock('backfill')
                q=dict(format='block-1',source=digest(g),blocks=blocks,maximum=sorted(map(sorted,best)),distance=distance)
                clock('block_issue')
            else:
                from conflict5.packing import generate
                stats=m['stats']=dict(ns={})
                target=(d,tokens) if route=='conflict' else graph.convert(g)
                a,q=generate(g,*target,'connected',None,stats)
                clock('conflict_extra');ns['conflict_extra']-=sum(stats['ns'].values());ns.update(stats['ns'])
            if route=='chains':
                from conflict5.chains import map_answer
                a=map_answer(a,view)
                clock('chain_restore')
        else:
            from control5.default import build
            a,q,m['stats'],idx=build(d,mode,P,full,mon,clock,r.get('queries'))
        stage='restore'
        if transform is not None:
            a=mem6.permute(a,transform,back=True)
            d=original
            q=dict(format='perm6',transform=transform,inner=q)
            clock('memory_restore')
        orig=translate(s,a,f,True,prepared=d)
        clock('front_restore')
        p=dict(format='DEFAULT5',input=digest(raw),answer=digest(orig),front=F,tree=tree,route=route,proof=q)
        a,p=json.loads(blob(orig)),json.loads(blob(p))
        clock('encode')
        stage='service'
        m['service_rebuilds']=int('histories' in r or 'originals' in r)
        service=serve(a,r,clock,idx,raw)
        stage='delivery'
        quota=dict(caps,proof_bits=min(caps['proof_bits'],meter.limits['bits']-inp-size(a)-size(service)))
        p,packet=W.select(p,quota,base,m)
        clock('proof_and_patch')
        stage='verify'
        m['review']=check(raw,a,p,limits=requested)
        clock('verify')
        bits=dict(input=inp,target=size(d),front=size(F),answer=size(a),proof=size(p),core=size(q),
                  archive=size(a['archive']),ledger=size(a['audit']),service=size(service))
        bits.update(packet=size(packet),needs_base=packet is not p,patch=m['delivery']['patch'])
        bits['total']=inp+bits['answer']+bits['proof']+bits['service']
        meter.check('bits',bits['total'])
        m.update(bits=bits,answer=result(a))
        clock('measure')
        out=dict(status='optimal' if a['plan'] is not None else 'infeasible',answer=a,attachments=p,certificate=p,service=service,packet=packet)
    except Exception as e:
        clock('stop_'+stage)
        z='limit' if isinstance(e,LIMITS) else 'unsupported' if isinstance(e,UNSUPPORTED) else 'inconclusive' if isinstance(e,MAYBE) else 'invalid' if stage in ('read','service') else 'rejected'
        out=dict(status=z,stage=stage,reason=f'{type(e).__name__}: {e}')
    if 'meter' in locals():m['counts']=dict(meter.c)
    m['status']=out['status'];out['metrics']=m
    clock('account');m['total_ns']=last-start
    return out

def run(raw,*,limits=None):
    z=_run(raw,limits=limits)
    z.pop('packet',None)
    return z

def receive(raw,a,packet,base=None,*,limits=None):
    try:
        W.before(W.split(limits)[1]['packet_bits'],'packet_bits',size(packet))
        p=W.reconstruct(packet,base)
    except LIMITS as e:raise Limit(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e
    return verify_all(raw,a,p,limits=limits)

class Session:
    """Optional local stream. Same input and final proof as the stateless entry."""
    def __init__(self):
        self._menus={};self._hot={};self._base=None;self._bits=0
    def cache_bits(self):return self._bits
    def run(self,raw,*,limits=None):
        start=tick()
        from core5.warm import footprint
        fresh={};nodes={}
        z=_run(raw,limits=limits,cache=(self._menus,fresh),base=self._base,hot=(self._hot,nodes,{}))
        m=z['metrics'];times=m['ns']
        if 'answer' in z:
            p=z['attachments'];t=tick()
            copy=json.loads(blob(p));retained=footprint([fresh,nodes,copy])
            b=m['bits']
            b.update(cache_before=self._bits,cache_after=retained,old_proof=size(self._base) if self._base else 0,
                transmitted=b['total']-b['proof']+b['packet'])
            self._hot=nodes;self._menus=fresh;self._base=copy;self._bits=retained
            times['cache_store']=tick()-t
        m['retained_bits']=self._bits
        m['total_ns']=tick()-start
        times['session_admin']=m['total_ns']-sum(times.values())
        return z
    def solve(self,raw,**kw):
        z=self.run(raw,**kw)
        if 'answer' not in z:raise Stop(z)
        return z['answer'],z['metrics'],z['attachments']

class Stop(Exception):
    def __init__(self,z):self.out=z;super().__init__(str(z.get('reason',z['status'])))
def solve(raw,**kw):
    z=run(raw,**kw)
    if 'answer' not in z:raise Stop(z)
    return z['answer'],z['metrics'],z['attachments']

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
