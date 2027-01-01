"""A cost profile and an equality partition determine one assignment instance."""
from collections import defaultdict
from itertools import product
from fractions import Fraction as Q
from math import lcm,prod
from functools import lru_cache
from time import perf_counter_ns as tick
from .wire import group,fits,assign,Limit,Undecided
from .syntax import need,num,blob
from .assignment import hungarian

def ledger(by,pi,people,bans,dep,stats):
    # Every original arc contributes separately. Scale weights per demand.
    r=len(by)-1; n=len(people)
    scale=[lcm(*(num(a['weight']).denominator for a in row)) for row in by]
    denom=prod(scale)
    C=defaultdict(list); pivot=defaultdict(list)
    i=0
    for j,row in enumerate(by):
        for a in row:
            w=int(scale[j]*num(a['weight']))
            if j!=pi: C[a['channel']].append((1<<i,w))
            else:
                g=group(a,bans); offer=(g,str(num(a['cost'])))
                if fits(dep,r+1,{offer}): pivot[a['channel']].append((g,w))
        if j!=pi: i+=1
    stats.update(ledger_states=0,extensions=0)
    def step(old,s,j):
        lower=r+j-n
        new={m:v for m,v in old.items() if m.bit_count()>=lower}
        cnt=0
        for m,(v,w) in old.items():
            if m.bit_count()<lower-1: continue
            for b,x in C[s]:
                if m&b: continue
                cnt+=1
                a,z=new.get(m|b,(0,0))
                new[m|b]=a+v,z+x*w
        stats['extensions']+=cnt;stats['ledger_states']+=len(new)
        return new
    pre=[{0:(1,1)}]
    for j,s in enumerate(people): pre.append(step(pre[-1],s,j+1))
    tail=pre[0]; total=0; mass=[0]*4
    for j in reversed(range(n)):
        s=people[j]
        if pivot[s]:
            a=z=0
            for m,(cnt,w) in pre[j].items():
                t=tail.get(((1<<r)-1)^m)
                if t: a+=cnt*t[0]; z+=w*t[1]
            for g,x in pivot[s]: total+=a; mass[g]+=z*x
        tail=step(tail,s,n-j)
    return total,[Q(w,denom) for w in mass]

def partitions(keys):
    if not keys:
        yield ()
        return
    for blocks in partitions(keys[:-1]):
        yield blocks+((keys[-1],),)
        for i,b in enumerate(blocks):
            yield blocks[:i]+(b+(keys[-1],),)+blocks[i+1:]

def charge_tables(by,pi,people,offers,dep,stats):
    # Distinct slots may denote the same pilot channel precisely within a block.
    rows=[row for i,row in enumerate(by) if i!=pi]; r=len(rows)
    unit=lcm(*(num(a['cost']).denominator for row in rows for a in row))
    ref=[]
    for row in rows:
        edges={}
        for a in row:
            j=a['channel']
            if j not in edges or num(a['cost'])<num(edges[j]['cost']): edges[j]=a
        ref.append(edges)
    f=lambda a:int(unit*num(a['cost']))
    R=sum(max((abs(f(a)) for a in row.values()),default=0) for row in ref)
    M=2*R+1
    common=[[f(row[j]) if j in row else M for j in people] for row in ref]
    options=[[None]+sorted(c for g,c in offers if g==i) for i in range(4)]
    stats.update(partitions=0,duals=0)
    bounds={}; feasible=[]
    for price in product(*options):
        S=tuple(i for i,c in enumerate(price) if c is not None)
        if not S: continue
        for blocks in partitions(S):
            stats['partitions']+=1
            dom=[set.intersection(*(set(offers[g,price[g]]) for g in b)) for b in blocks]
            if not all(dom) or len(people)<r+len(blocks): continue
            if not fits(dep,r+len(blocks),{(i,price[i]) for i in S}): continue
            C=common+[[0 if j in block else M for j in people] for block in dom]
            key=blob([price,blocks]).decode()
            proof=hungarian(C); bounds[key]=proof
            stats['duals']+=1
            if stats['duals']>10000: raise Limit('assignment certificate budget')
            pi_cols=proof['perm']; cost=sum(u[j] for u,j in zip(C,pi_cols))
            if cost>R: continue
            selected=[row[people[j]] for row,j in zip(ref,pi_cols)]
            pilots={g:offers[g,price[g]][people[j]][0] for b,j in zip(blocks,pi_cols[r:]) for g in b}
            feasible.append((S,{i:Q(price[i])+Q(cost,unit) for i in S},selected,pilots))
    return bounds,feasible

def strategy(d,S,charges,stats):
    # Worst accumulated price per hidden state in this public history.
    rule=d['rule']; layers=rule['layers']; h=len(layers)
    sets=[{b for j,b in enumerate(d['bans']) if g>>j&1} for g in S]
    moves={}
    @lru_cache(None)
    def value(t,history):
        stats['beliefs']+=1
        if stats['beliefs']>100000: raise Undecided('controller search budget')
        if t==h: return max(v for i,v in history)
        signals=defaultdict(list)
        for i,v in history: signals[layers[t][i]['obs']].append((i,v))
        actions={}; vals=[]
        for o,poss in signals.items():
            best=None
            for j,F in enumerate(sets):
                tail={}
                for i,v in poss:
                    state=layers[t][i]
                    if state['ban'] in F: break
                    legal=False
                    for edge in state['edges']:
                        if edge.get('cool') or ('fail' in edge and set(edge['fail'])!=F): continue
                        legal=True
                        u=edge['to']; x=v+charges[S[j]]+num(edge.get('fee',0))
                        tail[u]=max(tail.get(u,x),x)
                    if not legal: break
                else:
                    nxt=tuple(sorted(tail.items()))
                    z=value(t+1,nxt)
                    if z is not None and (best is None or z<best):
                        best=z; actions[o]=(j,nxt)
            if best is None: return
            vals.append(best)
        moves[t,history]=actions
        return max(vals)
    start=tuple(sorted((i,Q(0)) for i in rule['initial']))
    v=value(0,start)
    if v is None: return
    nodes=[]
    @lru_cache(None)
    def encode(t,x):
        if t==h: return -1
        j=len(nodes); nodes.append({})
        for o,(a,nxt) in moves[t,x].items(): nodes[j][o]=[a,encode(t+1,nxt)]
        return j
    encode(0,start)
    return v,dict(days=h,nodes=nodes)

def weights(S,w):
    T=sum(w); U=w[0]+w[2]; V=w[0]+w[1]
    base=[Q(0),V,U,U+V-T]
    excluded={base[g] for g in range(4) if g not in S}
    if len(excluded)>1: return
    x=next(iter(excluded)) if excluded else (max(Q(0),U+V-T)+min(U,V))/2
    W=[x,V-x,U-x,T-U-V+x]
    if all(W[g]>0 if g in S else W[g]==0 for g in range(4)): return W

def produce(comp,ns):
    d,p,by,people,dep,offers,plan=comp
    stats=dict(beliefs=0)
    t=tick(); n,w=ledger(by,p,people,d['bans'],dep,stats)
    ns['ledger']=tick()-t;t=tick()
    bounds,L=charge_tables(by,p,people,offers,dep,stats)
    ns['matching_proof']=tick()-t;t=tick()
    audit=[]; targets=[]
    for bit,ban in zip((0,1,2),[None]+d['bans']):
        low=min((c[S[0]] for S,c,_,_ in L if len(S)==1 and not S[0]&bit),default=None)
        mass=sum(x for i,x in enumerate(w) if not i&bit)
        need((mass==0)==(low is None),'original feasibility')
        targets.append(low)
        audit.append(dict(y=[],ban=ban,mass=str(mass),cost=None if low is None else str(low)))
    best=None
    for S,c,common,pilots in L:
        if len(S)>plan['effective_H'] or (best and len(S)>best[0]): continue
        W=weights(S,w)
        if not W: continue
        if any(min((c[g] for g in S if not g&f),default=None)!=t for f,t in zip((0,1,2),targets)): continue
        z=strategy(d,S,c,stats)
        if not z or (d.get('B') is not None and z[0]>num(d['B'])): continue
        if best and best<=(len(S),z[0]): continue
        best=(len(S),z[0]); chosen=S,c,W,common,pilots,z
    ns['search']=tick()-t;t=tick()
    a=dict(n=n,audit=audit,plan=None,archive=[])
    if best:
        S,c,W,common,pilots,(v,policy)=chosen
        rows=[]; alljobs=set()
        for g in S:
            es=common[:p]+[pilots[g]]+common[p:]
            a['archive'].append([[u['id']] for u in es])
            tasks=set().union(*(u.get('tasks',[]) for u in es)); alljobs|=tasks
            rows.append(dict(cost=str(c[g]),x=str(W[g]),fail=sorted(pilots[g].get('fail',[])),cool=[],tasks=sorted(tasks)))
        actual=assign(d,alljobs)
        need(actual is not None,'joint deployment')
        a['plan']=dict(bans=d['bans'],assignment=actual,rows=rows,value=str(v),policy=policy)
    ns['restore']=tick()-t
    return a,dict(format='pivot-profile/2',pivot=p,deployment=dep,bounds=bounds),stats
