"""INC6. One original JSON object; no solver, oracle, expected value or proof hints."""
import sys,json,argparse
from pathlib import Path
from time import perf_counter_ns as tick
from fractions import Fraction as Q
from hashlib import sha256
from collections import defaultdict
from math import prod
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from inc6_core5.uc_contract import read,save,result,blob,need,fields,names,nat,validate_input
from inc6_core5.protocol import Limit,Rejected,Unsupported,Inconclusive,Meter
from inc6_core5.source import schema
from inc6_core5.source.check import verify_front
from inc6_core5.source.codec import translate,raw_leaf
from inc6_core5.check import review
from inc6_core5.wire import delta,apply_delta,transmit
from inc6_profile5 import wire
from inc6_identity_default5 import wire as iw,model as im
from inc6_control5 import hz_common as hz,wire as cw
from inc6_control5.history_index import HistoryIndex,HistoryLimit
from inc6_conflict5 import wire as graph
sys.path.pop(0)
if str(ROOT) not in sys.path:sys.path.append(str(ROOT))
from inc6_memory6 import view
from inc6_bridge6 import verify as verify_bridge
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
        from inc6_memory6 import ReverseIndex as Index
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

def _check(raw,a,p,*,limits=None):
    t=tick()
    try:
        meter=Meter(limits)
        meter.check('bits',sum(map(size,(raw,a,p))))
        src,rule,r=unpack(raw)
        fields(p,'format input answer front tree route proof')
        need(p['format']=='DEFAULT5' and p['input']==digest(raw) and p['answer']==digest(a),'input or answer binding')
        s,f,d=decode(src,rule,p['front'])
        need((raw.get('problem',raw).get('domain')=='conflict-1')==(p['route']=='conflict'),'source kind')
        if p['route'] in ('binary','joint'):
            need(not special(d,r) and p['tree'] is not None,'finite contract')
            d=dict(d,tree=p['tree']);validate_input(d)
        else:need(p['tree'] is None,'unexpected tree')
        a=translate(s,a,f,prepared=d)
        u=tick(); q=p['proof']
        if p['route']=='binary':
            detail=review(d,a,q,limits);need(detail['ok'],'reject')
        elif p['route']=='bridge':
            detail=verify_bridge(d,r,a,q,limits,_check,digest)
        elif p['route']=='joint':
            from inc6_jdcore.check import review as joint_review
            detail=joint_review(d,a,q,limits)
            need(detail['ok'],'joint proof')
        elif p['route']=='profile':
            from inc6_profile5.verify import verify
            need(not special(d,r) and verify(d,a,q),'profile or objective')
            detail=dict(duals=len(q['bounds']),count='inclusion-exclusion')
        elif p['route']=='identity':
            from inc6_identity_default5.check import review as cold
            need(not special(d,r),'objective')
            detail=cold(d,a,q,im.Budget(None))
            need(detail['ok'],'identity')
        elif p['route']=='conflict':
            from inc6_conflict5.examine import verify as examine
            need(examine(raw.get('problem',raw),a,q),'graph proof')
            detail=dict(nodes=len(q['nodes']))
        elif p['route']=='chains':
            from inc6_conflict5.chains import identify,map_answer
            need(not special(d,r),'chains require ordinary finite control')
            g,view=identify(chain_normal(d))
            lifted=map_answer(a,view,True)
            need(blob(map_answer(lifted,view))==blob(a),'path identifiers')
            if q['format']=='block-1':
                from inc6_conflict5.blockcheck import verify_all as certified
            else:
                from inc6_conflict5.examine import verify as certified
            need(certified(g,lifted,q),'private chains')
            detail=dict(core=q['format'])
        else:
            need(p['route']=='period','route')
            from inc6_memory6 import verify_all as cold
            detail={}
            need(q['front'] is None and cold(obligation(d,r),a,q,report=detail),'control')
        return dict(ok=True,front_reverse_ns=u-t,independent_ns=tick()-u,detail=detail)
    except LIMITS as e:raise Limit(str(e)) from e
    except MAYBE as e:raise Inconclusive(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def serve(a,r,clock,index=None,raw=None):
    if type(a['audit'])==dict and r.get('queries') and index is None:
        from inc6_memory6 import ReverseIndex as Index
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
def _run(raw,*,limits=None,cache=None,options=None):
    start=last=tick();ns={};stage='read'
    m=dict(ns=ns,attempts=[],forward=0,retained_bits=0,service_rebuilds=0)
    def clock(k):
        nonlocal last
        v=tick(); ns[k]=ns.get(k,0)+v-last;last=v
    try:
        old,fresh=cache
        meter=Meter(limits)
        inp=size(raw);meter.check('bits',inp)
        src,rule,r=unpack(raw)
        m.update(domain=src['domain'],obligations=r,limits=meter.limits)
        clock('input')
        stage='compile'
        from inc6_core5.source.build import prove
        s=stars(src)
        src1=s if s is not None else src
        key=front_key(src1)
        if old.get('front',(None,))[0]==key:
            f=old['front'][1];m['front_reused']=True
        else:
            f=prove(src1);m['front_reused']=False
        fresh['front']=(key,f)
        F=dict(format='star5',inner=f) if s is not None else f
        clock('front_proof')
        s,f,d=decode(src,rule,F)
        clock('front_compile')
        target0=d
        stage='select'
        route='period' if special(d,r) else 'binary';tree=None;idx=None;comp=None
        g=raw.get('problem',raw)
        if g.get('domain')=='conflict-1':
            route='conflict';_,tokens=graph.convert(g);m['domain']='conflict-1'
        T=len(d['rule']['layers'])
        meter.peak('days',T) if route!='period' or limits and 'days' in limits else None
        if route=='binary' and T==1 and d['H'] in (1,2) and 'limits' in d:
            from inc6_conflict5.chains import identify
            try:
                g,view=identify(chain_normal(d))
                route='chains'
            except (graph.Unsupported,graph.Limit,ValueError,KeyError,TypeError,IndexError) as e:
                m['chain_skip']=str(e)
            clock('chain_recognition')
        if route=='chains':
            from inc6_conflict5.blockprobe import discover,profiles
            blocks=discover(g)
            quoted=None
            if 0<len(blocks)<=12:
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
        if route=='binary' and len(d['bans'])==2 and not d.get('must'):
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
                    route='identity'
                else:m['identity_skip']='large variable part'
            except (iw.Unsupported,iw.Limit) as e:
                m['identity_skip']=str(e)
            clock('identity_probe')
        if route=='binary':
            from inc6_core5.compile_paths import routes
            from inc6_core5.design import envelope
            from inc6_core5.increment import Cache,menus as local_menus,compile_cached
            from inc6_core5.repair import produce
            prior=old.get('binary',{})
            store=Cache(prior.get('cache'))
            menus=tuple(zip(*local_menus(d,store,meter)))
            clock('route_compile')
            tree,mode,m['design']=envelope(d,menus[0],meter.limits['arity'])
            if d.get('tree') is not None:
                tree=d['tree'];m['design']['applied']='given'
            d=dict(d,tree=tree); validate_input(d)
            m['cost']=mode
        elif route=='period':
            _,_,mode,P,full,mon=cw.protocol(obligation(d,r))
            cw.project(d,mode)
            m['registers']=P.info() if P else None
        clock('selection')
        stage='solve';m['route']=route;m['forward']=1
        m['attempts'].append(route)
        m['selected']=route
        witness=old.get('basis')
        moved=False
        if (witness and options.get('bridge',True) and route!=witness[2] and route!='conflict'
            and r.get('mode','finite')=='finite' and len(d['rule']['layers'])<=32):
            from inc6_bridge6 import propose
            probe=hz.Meter(work=200000,belief=12000)
            log=m['transfer']=dict(parent=witness[2])
            try:
                a,q=propose(target0,r,witness,probe,log)
                log['checked']=verify_bridge(target0,r,a,q,limits,_check,digest)
                if 'proof_bits' in options or 'packet_bits' in options or 'bits' in limits:
                    candidate=translate(s,a,f,True,prepared=target0)
                    layer=dict(format='DEFAULT5',input=digest(raw),answer=digest(candidate),
                               front=F,tree=None,route='bridge',proof=q)
                    receipt=serve(candidate,r,lambda k:None,raw=raw)
                    quote(layer,receipt,options,inp+size(receipt)+size(candidate),meter)
                moved=True;route='bridge';tree=None;d=target0
                m['route']=route;log['accepted']=True
            except Exception as exc:
                log.update(accepted=False,fallback=str(exc))
            log['work']=probe.report()
            clock('transfer_probe')
        m['table_search']=int(not moved)
        if moved:pass
        elif route=='binary':
            P0=compile_cached(d,tree,meter,store,clock,menus)
            a,q,state,stats=produce(P0,mode,'auto',store,prior,clock)
            state['cache']=store.fresh
            fresh['binary']=state
            m['cache']=store.report();m['stats']=stats
            clock('increment_finish')
        elif route=='profile':
            from inc6_profile6 import produce
            stages={}
            fresh['identity']=old.get('identity',{}).copy()
            a,q,m['stats']=produce(comp,stages,fresh['identity'])
            q['source']=digest(d)
            clock('profile_extra')
            ns['profile_extra']-=sum(stages.values())
            ns.update(stages)
        elif route=='identity':
            from inc6_id6 import produce
            stages=defaultdict(int)
            fresh['identity']=old.get('identity',{}).copy()
            a,q,m['stats']=produce(C,d,stages,fresh['identity'])
            clock('identity_extra')
            ns['identity_extra']-=sum(stages.values())
            ns.update(stages)
        elif route in ('conflict','chains'):
            if route=='chains' and quoted is not None:
                from inc6_conflict5.blockprobe import counts,answer
                best,alpha,distance,pair=quoted
                census=counts(g,blocks)
                clock('block_ledger')
                a=answer(g,blocks,census,alpha,distance,pair)
                clock('backfill')
                q=dict(format='block-1',source=digest(g),blocks=blocks,maximum=sorted(map(sorted,best)),distance=distance)
                clock('block_issue')
            else:
                from inc6_conflict5.packing import generate
                stats=m['stats']=dict(ns={})
                target=(d,tokens) if route=='conflict' else graph.convert(g)
                a,q=generate(g,*target,'connected',None,stats)
                clock('conflict_extra');ns['conflict_extra']-=sum(stats['ns'].values());ns.update(stats['ns'])
            if route=='chains':
                from inc6_conflict5.chains import map_answer
                a=map_answer(a,view)
                clock('chain_restore')
        else:
            from inc6_memory6 import build
            fresh['period']={}
            a,q,m['stats'],idx=build(d,mode,P,full,mon,clock,r.get('queries'),(old.get('period',{}),fresh['period']))
        if route in ('binary','profile','identity','chains'):
            fresh['basis']=(target0,a,route,tree,q)
        stage='restore' 
        orig=translate(s,a,f,True,prepared=d)
        clock('front_restore')
        p=dict(format='DEFAULT5',input=digest(raw),answer=digest(orig),front=F,tree=tree,route=route,proof=q)
        if route in ('binary','identity','profile') and len(d['demands'])<=5 and T==1 and (
            options.get('joint',False) or 'proof_bits' in options or 'packet_bits' in options or 'bits' in limits):
            from inc6_jdcore.exact import optimize
            candidates=[p];m['menu']=[]
            if 'joint' in old:
                last_tree,last_q=old['joint']
                candidate=dict(p,route='joint',tree=last_tree,proof=last_q)
                try:
                    _check(raw,orig,candidate,limits=limits)
                    candidates.append(candidate);m['joint_rebound']=True
                except Exception as ex:m['joint_retry']=str(ex)
            def select_owned():
                receipt=serve(orig,r,lambda k:None,raw=raw)
                overhead=inp+size(receipt)+size(orig)
                ranked=[]
                for j,candidate in enumerate(candidates):
                    try:
                        lengths=quote(candidate,receipt,options,overhead,meter)
                        m['menu'].append([j,*lengths])
                        ranked.append((lengths,j))
                    except Limit as ex:m['menu'].append([j,str(ex)])
                return candidates[min(ranked)[1]] if ranked else None
            chosen=select_owned() if len(candidates)>1 else None
            if chosen is None:
                try:
                    ans,diag=optimize(target0,a,lambda tree,q:dict(p,route='joint',proof=q,tree=tree),(0,1),limits)
                    m['joint']=diag
                    if ans is not None:
                        _check(raw,orig,ans[1],limits=limits)
                        candidates.append(ans[1])
                except Exception as ex:m['joint_stop']=str(ex)
                chosen=select_owned()
            if chosen is None:raise Limit('no admitted proof in bounded menu')
            p=chosen;q=p['proof'];route=m['route']=p['route']
            if route=='joint':fresh['joint']=(p['tree'],q)
            clock('joint_menu')
        a,p=json.loads(blob(orig)),json.loads(blob(p))
        clock('encode')
        stage='verify'
        m['review']=_check(raw,a,p,limits=limits)
        clock('verify')
        stage='service'
        m['service_rebuilds']=int('histories' in r or 'originals' in r)
        service=serve(a,r,clock,idx,raw)
        bits=dict(input=inp,target=size(d),front=size(F),answer=size(a),proof=size(p),core=size(q),
                  archive=size(a['archive']),ledger=size(a['audit']),service=size(service))
        bits['total']=inp+bits['answer']+bits['proof']+bits['service']
        meter.check('bits',bits['total'])
        m.update(bits=bits,answer=result(a))
        clock('measure')
        out=dict(status='optimal' if a['plan'] is not None else 'infeasible',answer=a,attachments=p,certificate=p,service=service)
    except Exception as e:
        clock('stop_'+stage)
        z='limit' if isinstance(e,LIMITS) else 'unsupported' if isinstance(e,UNSUPPORTED) else 'inconclusive' if isinstance(e,MAYBE) else 'invalid' if stage in ('read','service') else 'rejected'
        out=dict(status=z,stage=stage,reason=f'{type(e).__name__}: {e}')
    if 'meter' in locals():m['counts']=dict(meter.c)
    m['status']=out['status'];out['metrics']=m
    clock('account');m['total_ns']=last-start
    return out

from copy import deepcopy
from threading import RLock

def chain_normal(d):
    # Original grammar already checked by unpack/decode. Only two neutral fields.
    s=dict(d)
    if s.get('must')==[]:del s['must']
    s['arcs']=[{k:v for k,v in x.items() if k!='cool' or v!=[]} for x in d['arcs']]
    return s

def front_key(d):
    if d['domain']=='paths':return b'native'
    return blob([d['domain'],[None if k=='options' else
       [k,schema.topology(k,b),b.get('demand',b.get('inside',b.get('staff')))]
       for k,b in schema.parse(d)[1]]])

def split(limits):
    if limits is None:return {},{}
    need(type(limits) is dict,'limits')
    e={k:nat(v) for k,v in limits.items() if k in ('proof_bits','packet_bits')}
    return {k:v for k,v in limits.items() if k not in e},e

def cap(opts,k,n):
    if k in opts and n>opts[k]:raise Limit(f'{k}={n} > {opts[k]}')

def footprint(state):
    seen=set();stack=[state];b=0
    while stack:
        x=stack.pop()
        if id(x) in seen:continue
        seen.add(id(x));b+=sys.getsizeof(x)
        if isinstance(x,dict):stack.extend(x);stack.extend(x.values())
        elif isinstance(x,(tuple,list,set,frozenset)):stack.extend(x)
        elif isinstance(x,Q):stack.extend((x.numerator,x.denominator))
        elif hasattr(x,'__dict__') and not isinstance(x,type) and not callable(x):stack.append(vars(x))
    return 8*b

def seal(p,service,base):
    seq=1 if base is None else base['link']['seq']+1
    l=dict(seq=seq,previous=digest(base) if base is not None else None,receipt=digest(service))
    return dict(p,link=dict(l,stamp=digest([l,p])))

def quote(body,receipt,opts,overhead,meter):
    base=opts['_base']
    proof=seal(body,receipt,base)
    full=size(proof)
    cap(opts,'proof_bits',full)
    meter.check('bits',overhead+full)
    sent=full if base is None else min(full,size(delta(base,proof)))
    cap(opts,'packet_bits',sent)
    return full,sent

def unseal(p):
    body=dict(p);l=body.pop('link')
    fields(l,'seq previous receipt stamp')
    seq=nat(l['seq'])
    need(seq>0 and ((seq==1 and l['previous'] is None) or
         (seq>1 and type(l['previous']) is str and len(l['previous'])==64)),'sequence')
    need(type(l['receipt']) is str and len(l['receipt'])==64,'receipt binding')
    need(l['stamp']==digest([{k:v for k,v in l.items() if k!='stamp'},body]),'frame altered')
    return body

def check(raw,a,p,*,limits=None,service=None):
    try:
        lim,opts=split(limits)
        cap(opts,'proof_bits',size(p))
        body=unseal(p)
        m=_check(raw,a,body,limits=lim)
        expected=serve(a,unpack(raw)[2],lambda k:None,raw=raw)
        need(p['link']['receipt']==digest(expected),'wrong receipt binding')
        if service is not None:need(blob(expected)==blob(service),'wrong service receipt')
        Meter(lim).check('bits',sum(map(size,(raw,a,p,expected))))
        return m
    except LIMITS as e:raise Limit(str(e)) from e
    except MAYBE as e:raise Inconclusive(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def verify_all(raw,a,p,*,limits=None,service=None):
    return check(raw,a,p,limits=limits,service=service)['ok']
verify=verify_all

def verify_service(raw,a,p,service,*,limits=None):
    if type(service) is not dict:raise Rejected('missing service receipt')
    return verify_all(raw,a,p,limits=limits,service=service)

def reconstruct(packet,base=None):
    try:
        if base is not None:unseal(base)
        p=apply_delta(base,packet) if 'edit' in packet else packet
        unseal(p);l=p['link']
        need(l['previous']==(None if base is None else digest(base)) and
             l['seq']==(1 if base is None else 1+base['link']['seq']),'out of order')
        return p
    except LIMITS as e:raise Limit(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def receive(raw,a,packet,base=None,*,limits=None,service=None):
    cap(split(limits)[1],'packet_bits',size(packet))
    return verify_all(raw,a,reconstruct(packet,base),limits=limits,service=service)

class Session:
    """One committed generation per backend. No caller-owned mutable references."""
    def __init__(self,*,bridge=True,joint=False):
        self._box=({},None,0)
        self.opts=dict(bridge=bridge,joint=joint)
        self._lock=RLock()
    def cache_bits(self):return self._box[2]
    def run(self,raw,*,limits=None):
        with self._lock:return self._run_once(raw,limits)
    def _run_once(self,raw,limits):
        t=tick()
        old,base,before=self._box
        fresh=old.copy();stage='read'
        m=dict(ns={},forward=0,attempts=[])
        try:
            lim,opts=split(limits)
            raw=deepcopy(raw)
            stage='solve'
            z=_run(raw,limits=lim,cache=(old,fresh),options=dict(self.opts,**opts,_base=base))
            m=z['metrics'];ns=m['ns']
            if 'answer' in z:
                stage='receipt';start=tick()
                sv=serve(z['answer'],unpack(raw)[2],lambda k:None,raw=raw)
                need(blob(z['service'])==blob(sv),'service mismatch')
                ns['service_review']=tick()-start
                stage='seal';start=tick()
                p=seal(z['attachments'],sv,base)
                z['attachments']=z['certificate']=p
                bits=m['bits']
                total=bits['total']-bits['proof']+size(p)
                bits.update(proof=size(p),total=total)
                cap(opts,'proof_bits',size(p))
                Meter(lim).check('bits',total)
                ns['seal']=tick()-start
                stage='packet';start=tick()
                candidate=delta(base,p) if base is not None else None
                packet=transmit(p,candidate)
                z['packet']=packet
                ns['patch']=tick()-start;start=tick()
                bits.update(cache_before=before,old_proof=size(base) if base else 0,
                    patch=size(candidate) if candidate else None,packet=size(packet),needs_base=packet is candidate,
                    transmitted=total-size(p)+size(packet))
                cap(opts,'packet_bits',size(packet))
                need(blob(reconstruct(packet,base))==blob(p),'local patch reconstruction')
                ns['reconstruct']=tick()-start;start=tick()
                stage='cache_store'
                copy=json.loads(blob(p))
                after=footprint((fresh,copy))
                bits['cache_after']=after
                m=deepcopy(m);z['metrics']=m
                m['ns']['cache_store']=tick()-start
                self._box=(fresh,copy,after)
        except Exception as e:
            kind='limit' if isinstance(e,LIMITS) else 'invalid' if stage=='read' else 'rejected'
            z=dict(status=kind,reason=f'{type(e).__name__}: {e}',stage=stage,metrics=m)
        m.update(retained_bits=self.cache_bits(),status=z['status'],total_ns=tick()-t)
        m['ns']['session_admin']=m['total_ns']-sum(m['ns'].values())
        return z
    def solve(self,raw,**kw):
        z=self.run(raw,**kw)
        if 'answer' not in z:raise Stop(z)
        return z['answer'],z['metrics'],z['attachments']

def run(raw,*,limits=None):return Session().run(raw,limits=limits)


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
