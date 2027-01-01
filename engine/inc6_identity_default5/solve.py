"""Constructive side. No dependency on the verifier."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from itertools import product,combinations
from time import perf_counter_ns as now
from math import prod
from .wire import assign,Limit
from .policy import weights,strategy
from .flow import Bank
from .syntax import need
from .model import digest

def count(C):
    # Channel sweep. Equivalent demands need only multiplicities.
    sig=defaultdict(int)
    for R in C.rows:
        atoms={}
        for a in R:
            j,g,c,e,w=C.info[a['id']]
            n,v=atoms.get((j,g,e),(0,0))
            atoms[j,g,e]=n+1,v+w
        sig[tuple(sorted(atoms.items()))]+=1
    menus=defaultdict(list); rad=1
    for T,k in sig.items():
        for (j,g,e),(n,v) in T: menus[j].append((rad,k,g,e,n,v))
        rad*=k+1
    C.M.c['request_types']=len(sig)
    types=defaultdict(list)
    for j,t in C.P.items(): types[tuple(sorted(C.d['eligible'][t]))].append(t)
    changes={}; scale=1; bases=[]
    for group in types.values():
        bases.append((group,scale))
        for t in group: changes[t]=scale
        scale*=1+len(group)
    D={(0,0,0,0):(1,1)}; k=len(C.rows)
    for j in sorted(C.people,key=lambda j:len(menus[j])):
        inc=changes.get(C.P.get(j),0)
        nxt=dict(D); operations=0
        for (x,g,e,h),(n,w) in D.items():
            for step,size,f,u,t,z in menus[j]:
                copies=size-x//step%(size+1)
                if copies:
                    key=(x+step,g|f,e|u,h+inc)
                    a,b=nxt.get(key,(0,0))
                    nxt[key]=a+n*copies*t,b+w*copies*z
                    operations+=1
        D=nxt
        C.M.charge('states',len(D));C.M.charge('transitions',operations)
    allowed={}; masses=[0]*4; total=0
    for (x,g,e,h),(n,w) in D.items():
        if x!=rad-1: continue
        if (e,h) not in allowed:
            jobs=C.jobs(e)
            for L,s in bases: jobs.extend(L[:h//s%(len(L)+1)])
            allowed[e,h]=assign(C.d,jobs) is not None
        if allowed[e,h]: masses[g]+=w;total+=n
    return total,[Q(v,C.weight**k) for v in masses]

def domains(C,e):
    price=[{} for _ in C.rows]; offers=[defaultdict(dict) for _ in C.rows]
    for i,R in enumerate(C.rows):
        for a in R:
            j,g,c,u,w=C.info[a['id']]
            if u&~e: continue
            if j not in price[i] or c<price[i][j][0]: price[i][j]=(c,a)
            sel=offers[i][g,0 if C.lex else c]
            if j not in sel or c<C.info[sel[j]['id']][2]: sel[j]=a
    return price,offers

def ledger_min(C,bank):
    out=[None]*3
    for b,bit in enumerate((0,1,2)):
        for e in C.paid:
            slots=[]
            for R in C.rows:
                row={}
                for a in R:
                    j,g,c,u,w=C.info[a['id']]
                    if g&bit or u&~e: continue
                    row[j]=min(row.get(j,c),c)
                slots.append(row)
            z=bank.get(slots,e)
            if z is not None and (out[b] is None or z[0]<out[b]): out[b]=z[0]
    return out

def profiles(C,q):
    groups=defaultdict(list)
    for line in product(*(q[i] for i in C.V)):
        C.M.charge('branches')
        f=C.known
        for g,_ in line: f|=g
        groups[f].append(line)
    return groups

def patterns(C,S,T,q):
    # Recursive equality partition of variable occurrences. Merge identical local offers
    # on one channel by always choosing the same permitted original ID.
    v=len(C.V); places=[(r,i) for r in range(len(S)) for i in range(v)]
    if len(C.K)>len(C.people): return
    related=[([C.V.index(i) for i in I if i in C.V],b) for I,b in C.d.get('limits',[])]
    blocks=[]; users=[]; code=[[-1]*v for _ in S]
    def visit(t):
        C.M.charge('branches')
        if t==len(places):
            for J,b in related:
                if len({tuple((code[r][i],T[r][i]) for i in J) for r in range(len(S))})>b: return
            yield [dict.fromkeys(B,0) for B in blocks], [row[:] for row in code]
            return
        r,i=places[t]; D=set(q[C.V[i]][T[r][i]])
        for a in range(len(blocks)):
            if r in users[a]: continue
            old=blocks[a]; new=D&old
            if new:
                code[r][i]=a; users[a].add(r); blocks[a]=new
                yield from visit(t+1)
                blocks[a]=old; users[a].remove(r)
        if len(blocks)+len(C.K)<len(C.people):
            code[r][i]=len(blocks);blocks.append(D);users.append({r})
            yield from visit(t+1)
            blocks.pop();users.pop()
    yield from visit(0)

def witness_prices(C,e,S,T,q,locked,low,bank):
    if None in low or (C.blind and 0 not in S):return
    radius=C.radius
    scale=2*radius+1
    parts=[[i for i,g in enumerate(S) if not g&bit] for bit in (0,1,2)]
    primary=sum(low)*scale
    fixed=[{j:(3*scale+int(C.blind))*c for j,c in R.items()} for R in locked]
    for blocks,code in patterns(C,S,T,q):
        local=[[{j:C.info[a['id']][2] for j,a in q[i][t].items()} for i,t in zip(C.V,row)] for row in T]
        for W in product(*parts):
            C.M.charge('branches')
            coefficients=[scale*W.count(r)+int(C.blind and g==0) for r,g in enumerate(S)]
            weighted=[D.copy() for D in blocks]
            for r,row in enumerate(code):
                for a,b in enumerate(row):
                    for j in weighted[b]:weighted[b][j]+=coefficients[r]*local[r][a][j]
            z=bank.get(fixed+weighted,e)
            if z is None or z[0]>primary+radius:continue
            chosen=z[1]
            core=sum(R[j] for R,j in zip(locked,chosen))
            free=chosen[len(locked):]
            costs={g:Q(core+sum(local[r][a][free[b]] for a,b in enumerate(code[r])),C.cost)
                   for r,g in enumerate(S)}
            yield code,chosen,costs

def produce(C,source,ns):
    d=C.d;bank=Bank(C,ns)
    tick=now(); n,m=count(C)
    ns['ledger_count']=now()-tick
    tick=now(); before=sum(ns.values())
    low=ledger_min(C,bank)
    ledger=[]
    for i,bit in enumerate((0,1,2)):
        mass=sum((m[g] for g in range(4) if not g&bit),Q(0))
        need((low[i] is None)==(mass==0),'mass/price mismatch')
        ledger.append(dict(y=[],ban=([None]+d['bans'])[i],mass=str(mass),
                           cost=None if low[i] is None else str(Q(low[i],C.cost))))
    ns['ledger_build']=now()-tick-(sum(ns.values())-before)
    a=dict(n=n,audit=ledger,plan=None,archive=[])
    stats=dict(beliefs=0)
    tick=now();before=sum(ns.values())
    supports={}
    if n:
        for h in range(1,min(4,d['H'])+1):
            for S in combinations(range(4),h):
                W=weights(S,m)
                if W: supports[S]=W
    best=None
    if supports:
        for e in C.paid:
            price,q=domains(C,e)
            locked=[{j:x for j,(x,a0) in price[i].items()} for i in C.K]
            menu=profiles(C,q)
            for S,W in supports.items():
                for T in product(*(menu[g] for g in S)):
                    C.M.charge('branches')
                    if C.lex:
                        for code,chosen,costs in witness_prices(C,e,S,T,q,locked,low,bank):
                            begin=now();pol=strategy(d,S,costs,stats);ns['strategy']+=now()-begin
                            if pol and (d.get('B') is None or pol[0]<=Q(d['B'])):
                                if best is None or (len(S),pol[0])<best:
                                    best=len(S),pol[0]
                                    witness=S,W,T,code,chosen,price,q,costs,pol
                        continue
                    extras=[sum(x for _,x in row) for row in T]
                    # The empty-ban column pins down the only possible common cost.
                    required=low[0]-min(extras)
                    if any(min((x+required for x,g in zip(extras,S) if not g&b),default=None)!=L
                           for b,L in zip((1,2),low[1:])): continue
                    costs={g:Q(x+required,C.cost) for g,x in zip(S,extras)}
                    evaluated=False
                    for blocks,code in patterns(C,S,T,q):
                        z=bank.get(locked+blocks,e)
                        if z is None or z[0]!=required or evaluated: continue
                        evaluated=True
                        begin=now()
                        pol=strategy(d,S,costs,stats)
                        ns['strategy']+=now()-begin
                        if pol and (d.get('B') is None or pol[0]<=Q(d['B'])):
                            if best is None or (len(S),pol[0])<best:
                                best=len(S),pol[0]
                                witness=S,W,T,code,z[1],price,q,costs,pol
                        # Every realization of this quote has the same continuation game.
    ns['profiles']=now()-tick-(sum(ns.values())-before)
    tick=now()
    if best:
        S,W,T,code,chosen,price,q,costs,(v,policy)=witness
        rows=[]; jobs=set()
        for r,g in enumerate(S):
            A=[None]*len(C.rows)
            for i,j in zip(C.K,chosen): A[i]=price[i][j][1]
            for b,i in enumerate(C.V): A[i]=q[i][T[r][b]][chosen[len(C.K)+code[r][b]]]
            a['archive'].append([[x['id']] for x in A])
            task=sorted({t for x in A for t in x.get('tasks',[])})
            jobs.update(task)
            rows.append(dict(fail=sorted({b for x in A for b in x.get('fail',[])}),
                             cool=[],x=str(W[g]),cost=str(costs[g]),tasks=task))
        dep=assign(d,jobs);need(dep is not None,'deployment')
        a['plan']=dict(bans=d['bans'],rows=rows,policy=policy,value=str(v),assignment=dep)
    ns['restore']=now()-tick
    tick=now()
    certificate=dict(format='identity-flow/1',source=digest(source),shape=C.L,networks=bank.records)
    ns['certificate']+=now()-tick
    stats.update(edges=bank.edges,supports=len(supports),**C.M.c)
    return a,certificate,stats

