"""Original-only planning, no answer inputs."""
from fractions import Fraction as Q
from math import prod
import proof6 as W

def canonical_chain(d):
    z=dict(d)
    if not z.get('must'):z.pop('must',None)
    z.pop('tree',None)
    if z.get('B') is not None:z['B']=str(Q(z['B']))
    arcs=z['arcs']=[]
    for a in d['arcs']:
        v=dict(a)
        for key in ['cool','tasks','fail']:
            if v.get(key)==[]:v.pop(key)
        if v.get('channel') is None:v.pop('channel',None)
        for k in ['cost','weight']:
            n=Q(v[k]);v[k]=int(n) if n.denominator==1 else str(n)
        arcs.append(v)
    groups=[(J,b) for J,b in d.get('limits',[]) if b<d['H']]
    if all(b==1 for J,b in groups):
        z['limits']=[[sorted({i for J,b in groups for i in J}),1]] if groups else []
    rule=d['rule']
    def state(s):
        return dict(s,edges=[{k:v for k,v in e.items() if k!='fee' or Q(v)!=0} for e in s['edges']])
    z['rule']=dict(rule,initial=sorted(rule['initial']),layers=[[state(s) for s in L] for L in rule['layers']])
    return z

def start(d,r,c):
    return dict(demands=len(d['demands']),arcs=len(d['arcs']),target_proof=c['proof_bits'],
        goal=r.get('mode','finite'),registers=r.get('memory'),ledger=r.get('ledger','full'),
        bids=[],counts={},screens=[],global_search_limit=1)

def bid(d,m,plan,comp,info):
    if comp is None:return 'identity'
    p=comp[-1]
    n=len(d['demands']);a=len(d['arcs'])
    v=len(info['variable'])
    p1=p['ledger_masks']+p['matching_bound']+a
    p2=(1<<min(30,n))*info['masks']+prod(info['active_quotes'])*max(1,v)*info['masks']+a
    cap=plan['target_proof']
    prices={'profile':(p1,128*p['price_profiles']*(n+2)),
            'identity':(p2,256*(n+1)*info['masks']*prod(info['active_quotes']))}
    for name,(jobs,wire) in prices.items():
        plan['bids'].append(dict(route=name,jobs=jobs,wire=wire,
             score=jobs*max(cap,1)+wire*(1+a)))
    return min(plan['bids'],key=lambda x:x['score'])['route']

def commit(plan,d,m,route,tree,F,caps,base,inp,meter):
    plan['selected']=route
    plan['price']=m.get('cost',{'period':'controller','conflict':'connected','profile':'matching-dual',
        'identity':m.get('identity',{}).get('pricing'),'chains':'block' if m.get('block_accepted') else 'connected'}.get(route))
    plan['tree']=tree
    plan['policy']=policy=W.policy(route,F,caps,tree)
    plan['fallback']='same gates only' if route=='binary' and m.get('cost') in ('pair','mod') else 'stop'
    for k in ['chain_skip','block_skip','profile_skip','identity_skip']:
        if k in m:plan['screens'].append(dict(candidate=k[:-5],reason=m[k]))
    if route in ('chains','profile','identity'):
        plan['screens'].append(dict(candidate='binary',reason='specialist precedence',heuristic=True))
    if route=='binary':
        plan['pressure']=m['design']['resource_model']['screening']
    design=m.get('design',{})
    blocks=m.get('blocks_tested',0)
    plan['counts']=dict(commit=1,bids=len(plan['bids']),splits=design.get('splits',0),
        eliminations=design.get('affine',{}).get('updates',0),channel_scans=m.get('mem6',{}).get('scans',0),
        block_masks=(1<<blocks) if 0<blocks<=12 and 1+(1<<blocks)<=caps['plan_steps'] else 0)
    plan['steps']=sum(plan['counts'].values())
    W.before(caps['plan_steps'],'plan_steps',plan['steps'])
    W.before(caps['proof_bits'],'proof_bits',policy['lower'])
    W.before(caps['packet_bits'],'packet_bits',policy['lower'] if base is None else min(policy['lower'],W.bits({'base':'0'*64,'edit':[]})))
    meter.check('bits',inp+policy['lower'])
