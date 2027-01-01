"""Recognition only. No filename, result, graph trial or menu is used."""
from .syntax import need, validate_input, num
from collections import defaultdict
from math import prod
import re

class Unsupported(ValueError): pass
class Limit(Exception): pass
class Undecided(Exception): pass

def require(ok, reason):
    if not ok: raise Unsupported(reason)

def translate(x):
    # Preserve PIVOT wire v1's order in the delivered archive, including E8,E9.
    need(type(x)==dict and set(x)==set("events kind mixed pilot seats H B blind".split())
         and x["kind"]=="pivot-v1","pivot-v1 fields")
    E=x['events']; P=x['pilot']
    need(type(E)==dict and len(E)>1 and type(P)==str and P in E and
         type(x['blind'])==type(x['mixed'])==bool,"fields")
    need(type(x['seats'])==type(x['H'])==int and 0<=x['H']<=4 and x['seats']>=len(E),"bounds")
    need(x['B'] is None or type(x['B'])==int,"integer budget")
    for i,js in E.items():
        need(type(i)==str and re.fullmatch('E[1-9][0-9]*',i) and type(js)==list and
             all(type(j)==int and j>0 for j in js) and len(js)==len(set(js)),"incidence")
    order=[P]+sorted(set(E)-{P},key=lambda i:int(i[1:]))
    if len(E)>=4 and {'E8','E9'}<=set(order[1:]):
        order=[i for i in order if i not in {'E8','E9'}]+['E8','E9']
    A=[]; tasks={}
    for i in order:
        for j in E[i]:
            g=(j-1)%4
            f=([],["A"],["B"],["A","B"])[g] if i==P else []
            c=[6,2,3,0][g] if i==P else ((int(i[1:])*j+1)%4 if x['mixed'] else 0)
            w=[1,1,1,9][g] if i==P else 1+(int(i[1:])+j)%3
            t=f'p{j}'
            tasks[t]=['S']
            A.append(dict(id=i+'/'+t,src=i,dst=i+'!',cost=c,weight=w,fail=f,channel=t,tasks=[t]))
    d=dict(domain='paths',arcs=A,demands=[[i,i+"!"] for i in order],pools={'S':x['seats']},eligible=tasks,
           bans=['A','B'],H=x['H'],B=x['B'],limits=[[list(range(1,len(E))),1]],
           rule=dict(initial=[0,1],layers=[[dict(ban=b,obs='?' if x['blind'] else b,edges=[dict(to=0)]) for b in ['A','B']]]))
    validate_input(d)
    return d

def original(x):
    if type(x)==dict and x.get("kind")=="pivot-v1": return translate(x)
    require(type(x)==dict and x.get('domain')=='paths','paths or pivot-v1 required')
    validate_input(x)
    return x

def assign(d,tasks):
    # One concrete deployment on the original pools.
    tasks=sorted(tasks); occupants={}
    def aug(t,seen):
        for p in d['eligible'][t]:
            for j in range(min(d['pools'][p],len(tasks))):
                x=p,j
                if x in seen: continue
                seen.add(x)
                if x not in occupants or aug(occupants[x],seen):
                    occupants[x]=t
                    return True
        return False
    for t in tasks:
        if not aug(t,set()): return None
    return {t:p for (p,j),t in occupants.items()}

def group(a,bans):
    return sum(1<<bans.index(b) for b in a.get("fail",()))

def deployment(d,by,pi,people):
    used=defaultdict(set); channels=defaultdict(set); price=defaultdict(set)
    for i,row in enumerate(by):
        for a in row:
            if i==pi: price[group(a,d['bans']),str(num(a['cost']))].add(a['id'])
            channels[a['channel']].add(a['id'])
            for t in a.get('tasks',()): used[t].add(a['id'])
    if len(used)>600: raise Limit('deployment task budget')
    allfit=assign(d,used)
    if allfit is not None: return dict(mode='all',dispatch=allfit)
    choices={tuple(sorted(d['eligible'][t])) for t in used}
    require(len(choices)==1,'deployment eligibility varies and all-task union fails')
    core={i:{a['id'] for a in row} for i,row in enumerate(by) if i!=pi and row}
    ch={frozenset(v):k for k,v in channels.items()}
    types={}; load={x:0 for x in people}; flexible=defaultdict(list)
    for t,A in sorted(used.items()):
        mandatory=next((i for i,S in core.items() if S<=A),None)
        tokens=[list(u) for u,S in price.items() if S<=A]
        if mandatory is not None: types[t]=['fixed',mandatory]
        elif tokens and set.union(*(price[tuple(u)] for u in tokens))==A:
            types[t]=['offer',sorted(tokens)]
        j=ch.get(frozenset(A))
        if j is None:
            require(t in types,'task incidence not fixed, offer-driven or channel-private')
        elif t in types: flexible[j].append(t)
        else: types[t]=['person',j]; load[j]+=1
    # Any flexible task has only one possible private owner. Equalize at
    # the largest forced load, the least possible size for a private bundle.
    unit=max(load.values(),default=0)
    for j,v in load.items():
        require(v+len(flexible[j])>=unit,'unequal channel-private loads')
        for t in flexible[j][:unit-v]: types[t]=['person',j]
    return dict(mode='uniform',types=types,unit=unit,
                seats=sum(d['pools'][p] for p in next(iter(choices))))

def fits(dep,n,offers):
    if dep['mode']=='all': return True
    w=dep['unit']*n
    for kind,arg in dep['types'].values():
        if kind=='fixed' or (kind=='offer' and any(tuple(x) in offers for x in arg)):
            w+=1
    return w<=dep['seats']

def compile_input(x):
    d=original(x)
    D=d['demands']; k=len(D); limits=d.get('limits',[])
    require(k>=2 and len(d['bans'])==2 and not d.get('must') and limits,
            'need two bans, no mandatory channel and a common projection')
    require(len({v for endpoints in D for v in endpoints})==2*k,'distinct isolated demand ends')
    index={tuple(pair):i for i,pair in enumerate(D)}
    by=[[] for _ in D]; shared=set(); people=set()
    for J,b in limits:
        if b==1: shared.update(J)
    for a in d['arcs']:
        q=(a['src'],a['dst'])
        require(q in index and a.get('channel') and not a.get('cool'),
                'direct, channel-bearing, cooldown-free arcs only')
        by[index[q]].append(a); people.add(a['channel'])
    owners={i for i,row in enumerate(by) if any(a.get('fail') for a in row)}
    candidates=[i for i in range(k) if owners<={i} and set(range(k))-{i}<=shared]
    require(candidates,'non-pivot coordinates not locked or carrying failure')
    p=candidates[0]; H=d['H']
    for J,b in limits:
        if p in J or b==0: H=min(H,b)
    if k>14 or len(people)>30 or len(d['arcs'])>3000: raise Limit('14 demands, 30 channels, 3000 arcs')
    if len(d['rule']['layers'])>25: raise Limit('25-day limit')
    people=sorted(people)
    dep=deployment(d,by,p,people)
    offers=defaultdict(lambda:defaultdict(list))
    for a in by[p]:
        offers[group(a,d['bans']),str(num(a['cost']))][a['channel']].append(a)
    counts=[sum(g==i for g,c in offers) for i in range(4)]
    fee_profiles=prod(x+1 for x in counts)-1
    if fee_profiles>10000: raise Limit('price profile budget')
    plan=dict(method='pivot',pivot=p,days=len(d['rule']['layers']),events=k,people=len(people),
        ledger_masks=1<<(k-1),price_counts=counts,price_profiles=fee_profiles,
        matching_bound=15*fee_profiles,deployment=dep['mode'],effective_H=H,
        rule='public information sets with hidden accrued charges',
        detail='unit projections fix all common arcs; minimum common charge per price profile and identity partition')
    return d,p,by,people,dep,offers,plan
