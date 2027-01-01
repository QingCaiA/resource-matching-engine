"""Independent verifier. No producer, AP arithmetic, price search or game solver imports."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import floor
from .raw_audit import inspect_raw
from .lower import gives_positive
from .rebuild import rebuild
from .uc_contract import need,nat,num,fields,validate_input
from .protocol import Meter,select,unit,arity

def descend(rule,K,cap,bill,count,tree,t,plays,m):
    # Read only one specified adverse signal vector. No search for a worse signal.
    m('steps')
    need(type(tree) is list,'counterplay shape')
    if t==len(rule['layers']):
        need(tree==[] and cap is not None,'terminal / unbounded legal continuation')
        fee=sum(max(cost for q,cost in hist) for hist,prev in plays)
        need(bill(count)+fee>len(plays)*cap,'insufficient terminal lower bound')
        m('terminal_checks')
        return
    need(len(tree)==2 and all(type(z) is list for z in tree),'missing public branch')
    signals,children=tree
    need(len(signals)==len(plays),'arity of signals')
    choices=[]
    L=rule['layers'][t]
    for (hist,prev),o in zip(plays,signals):
        part=[(L[q],a) for q,a in hist if L[q]['obs']==o]
        need(part,'unreachable signal')
        options=[]
        for j,(_,f,c) in enumerate(K):
            if prev!=-1 and K[prev][2]&c:continue
            nxt=[]
            for s,a in part:
                if s['ban'] in f:break
                edges=[(e['to'],a+Q(e.get('fee',0))) for e in s['edges']
                       if ('fail' not in e or frozenset(e['fail'])==f) and
                          ('cool' not in e or frozenset(e['cool'])==c)]
                if not edges:break
                m('steps',len(edges))
                nxt.extend(edges)
            else:options.append((nxt,j))
        choices.append(options)
    it=iter(children)
    for group in product(*choices):
        cnt=list(count)
        for _,j in group:cnt[j]+=1
        descend(rule,K,cap,bill,tuple(cnt),next(it,None),t+1,group,m)
    need(list(it)==[],'extra action')

def verify_slice(d,root,K,gates,columns,cap,entry,m):
    _,kind,maps,reasons=entry
    need(kind in ('rank','one') and type(reasons) is list,'root proof')
    inside=set()
    def walk(i):
        if i in inside:return
        inside.add(i)
        for e in gates[i]:
            if e[0]=='P':walk(e[1]);walk(e[2])
    walk(root)
    if kind=='one':need(maps is None,'one color format')
    else:need(type(maps) is list and len(maps)==len(inside),'missing gates')
    incoming={}
    for pos,i in enumerate(sorted(inside)):
        route=maps[pos] if kind!='one' else None
        need(kind=='one' or type(route) is list,'color list')
        bag=incoming[i]=[];j=0
        def insert(e):
            nonlocal j
            m('trials')
            if kind=='one':r=0
            else:
                need(j<len(route),'missing child pair')
                r=nat(route[j])
            j+=1
            need(r<=len(bag),'noncanonical color')
            if r==len(bag):bag.append([]);m.peak('width',len(bag))
            bag[r].append(e)
        for e in gates[i]:
            if e[0]=='L':insert(e[3])
            else:
                a,b=e[1:]
                for x in range(len(incoming[a])):
                    for y in range(len(incoming[b])):insert((a,x,b,y,None))
        need(kind=='one' or j==len(route),'extra child pair')
    need(len(reasons)==len(incoming[root]),'missing color')
    @lru_cache(None)
    def low(i,z,f):
        m('steps')
        def cost(e):
            if len(e)==5 and e[-1] is None:return low(e[0],e[1],f)+low(e[2],e[3],f)
            return sum(p*n for p,n in zip(e,f))
        return min(cost(e) for e in incoming[i][z])
    for z,reason in enumerate(reasons):
        m('root_colors')
        need(type(reason) is list and reason,'exclusion')
        def bill(f):return low(root,z,f)
        if reason[0]=='column':
            need(len(reason)==2 and nat(reason[1]) in columns,'missing column')
            mask=reason[1]
            for j in range(len(K)):
                if mask>>j&1:
                    need(bill(tuple(int(i==j) for i in range(len(K))))>columns[mask],'column may attain minimum')
        else:
            need(len(reason)==3 and reason[0]=='play' and nat(reason[1]) in (1,2),'play')
            start=([(i,Q(0)) for i in d['rule']['initial']],-1)
            m('plays_'+str(reason[1]))
            descend(d['rule'],K,cap,bill,(0,)*len(K),reason[2],0,(start,)*reason[1],m)
    low.cache_clear()

def review(d,a,p,limits=None):
    m=Meter(limits)
    validate_input(d)
    m.peak('days',len(d['rule']['layers']))
    fields(p,'format arity obligations')
    need(p['format']=='BINARY-4' and type(p['obligations']) is list,'certificate format')
    L=inspect_raw(d,a,m)
    h=arity(d,L,a['n'])
    need(nat(p['arity'])==h,'padded arity')
    m.peak('arity',h)
    tree=select(d,'auto')[0]
    gates,roots=rebuild(d,L,tree,h,m)
    target=a['plan']
    last=len(target['rows']) if target is not None else h
    need(last<=h,'length')
    U=unit(d)
    budget=None if d.get('B') is None else Q(floor(Q(d['B'])*U),U)
    expected=[]
    for i,S in roots.items():
        words=[(sorted(f),sorted(c)) for u,f,c in S]
        k=len(set(S))
        if words==sorted(words) and len(set(S[:k]))==k and k<=last:
            expected.append((k,i,S[:k]))
    need(len(expected)==len(p['obligations']),'root missing / extra')
    lengths=[0]*last
    for (k,i,K),entry in zip(sorted(expected),p['obligations']):
        lengths[k-1]+=1
        need(type(entry) is list and len(entry)>=2 and nat(entry[0])==i,'root id')
        masks={};floors=[None]*k;possible=True
        for c in a['audit']:
            S=[j for j,(_,f,y) in enumerate(K) if c['ban'] not in f and y.isdisjoint(c['y'])]
            if bool(S)!=(c['cost']!=None):possible=False;break
            if S:
                v=num(c['cost']);mask=sum(1<<j for j in S)
                if masks.setdefault(mask,v)!=v:possible=False;break
                for j in S:
                    if floors[j]==None or floors[j]<v:floors[j]=v
        if not possible or not gives_positive([(f,y,floors[j]) for j,(_,f,y) in enumerate(K)],a['audit']):
            need(entry==[i,'mass'],'static rejection')
            m('static')
            continue
        cap=num(target['value'])-Q(1,U) if target and k==last else budget
        if entry[1]=='mod':
            from .verify_mod import verify_mod
            verify_mod(d,i,K,gates,cap,entry,m)
        else:
            if entry[1]=='dict':
                need(len(entry)==5 and type(entry[3])==type(entry[4])==list,'dictionary')
                _,_,maps,pool,ref=entry
                need(all(nat(x)<len(pool) for x in ref) and set(ref)==set(range(len(pool))),'dictionary ids')
                entry=[i,'rank',maps,[pool[x] for x in ref]]
            need(len(entry)==4,'live root needs price proof')
            verify_slice(d,i,K,gates,masks,cap,entry,m)
    return dict(ok=True,obligation='shorter+strict' if target else 'all_lengths',roots_by_length=lengths,
                gates=len(gates),branches=sum(map(len,gates)),counts=dict(m.c))
