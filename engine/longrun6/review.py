"""Cold reverse fold. Reads the branching certificate against the original graph."""
from collections import Counter
from itertools import combinations
from .wire import *
from .source.check import inspect,action
from .source.codec import raw_leaf
from .challenge import Review

O=frozenset();zero=(O,O,O,O)
def feasible(C,jobs):
    # Alternating search on actual pool vertices (not the solver's cloned slots).
    alloc={s:set() for s in C.d['pools']}
    for t in sorted(jobs,reverse=True):
        prev={};Q0=[t];dest=None
        for j in Q0:
            for p in reversed(C.d['eligible'][j]):
                C.m.pay()
                if p in prev:continue
                prev[p]=j
                if len(alloc[p])<C.d['pools'][p]:
                    dest=p;break
                Q0.extend(sorted(alloc[p]))
            if dest is not None:break
        if dest is None:return False
        while True:
            j=prev[dest]
            if j==t:alloc[dest].add(t);break
            p=next(u for u in alloc if j in alloc[u])
            alloc[p].remove(j);alloc[dest].add(j);dest=p
    return True
def reverse(C,f):
    m=C.m
    fields(f,'format cuts')
    need(f['format']=='branch-1' and type(f['cuts']) is list and len(f['cuts'])==len(C.leaves),'front coverage')
    budget=m.cfg['states'];raw=[];globalU=set(C.d.get('must',[]));seen=set()
    for (k,b),cut in zip(C.leaves,f['cuts']):
        budget=inspect(k,b,cut,budget)
        L=[];local=set()
        for j in range(len(b['options']) if cut is None else len(cut['layers'])):
            u,c,w,z=action(k,b,j);local.update(u)
            S=(frozenset(u),*(frozenset(v for a in z for v in a.get(key,())) for key in ('fail','cool','tasks')))
            L.append((S,num(c),num(w)))
        globalU.update(seen&local);seen.update(local);raw.append(L)
    def add(M,E,N,W,T,h):
        k,v,U=M.get(E,(0,Q(0),[]))
        M[E]=(k+N,v+W,sorted(T+U)[:h])
    def read(i,h):
        cut=f['cuts'][i];L=raw[i]
        if cut is None:
            M={}
            for j,((u,a,b,t),v,w) in enumerate(L):
                m.pay(1,'steps')
                add(M,(u&globalU,a,b,t),1,w,[(v,(j,))],h)
            return M
        first={s:j for j in reversed(range(len(L))) for s in L[j][0][0]}
        suffix=[{zero:(1,Q(1),[(Q(0),(0,))])} if ok else {} for ok in cut['final']]
        for j in reversed(range(len(L))):
            (U,F,Y,T),c,w=L[j]
            remove={s for s in U if first[s]==j and s not in globalU}
            prior=[]
            for edges in cut['layers'][j]:
                M={}
                for bit in (1,0):
                    if edges[bit]<0:continue
                    for (u,a,b,t),(k,v,rank) in suffix[edges[bit]].items():
                        m.pay(1,'steps')
                        if bit:
                            if U&u:continue
                            E=((U|u)-remove,F|a,Y|b,T|t)
                            add(M,E,k,v*w,[(p+c,(x[0]+(1<<j),)) for p,x in rank],h)
                        else:add(M,(u-remove,a,b,t),k,v,rank,h)
                prior.append(M)
            suffix=prior;size=sum(map(len,suffix));m.cap('width',size);m.pay(size,'states')
        return suffix[0]
    # Derive atoms again by repeated refinement of all nonlocked indices.
    pins={i for g,b in C.d.get('limits',[]) if b==1 and b<C.h for i in g}
    parts=[set(range(len(raw)))-pins]
    for g,b in C.d.get('limits',[]):
        if b<C.h:parts=[y for x in parts for y in (x&set(g),x-set(g)) if y]
    if pins:parts.append(pins)
    parts=[sorted(x) for x in parts if x]
    need(sorted(parts)==sorted(C.cells),'projection atoms')
    pieces=[]
    for I in parts:
        h=1 if I[0] in pins else (max(C.h,1) if any(w and w[2] and C.P.sizes[i]>1 for i,w in enumerate(C.P.write)) else 1)
        M={zero:(1,Q(1),[(Q(0),())])}
        for i in reversed(I):
            N={}
            for E,(k,v,L) in read(i,h).items():
                for H,(r,b,T) in M.items():
                    m.pay(1,'joins')
                    if E[0]&H[0]:continue
                    add(N,tuple(a|c for a,c in zip(E,H)),k*r,v*b,[(p+u,x+y) for p,x in L for u,y in T],h)
            M=N;m.cap('width',len(M))
        pieces.append(M)
    mat={};pool={};rows=[]
    for kv in product(*(p.items() for p in pieces)):
        m.pay(1,'joins')
        E,D=zip(*kv)
        u,f,y,t=[O.union(*v) for v in zip(*E)]
        if len(u)!=sum(len(a[0]) for a in E) or not u.issuperset(C.d.get('must',[])):continue
        if t not in pool:pool[t]=feasible(C,t)
        if not pool[t]:continue
        price=sum(a[2][0][0] for a in D)
        k,w,p=mat.get((f,y),(0,Q(0),price))
        mat[f,y]=k+prod(v[0] for v in D),w+prod(v[1] for v in D),min(p,price)
        for rank in product(*(a[2] for a in D)):
            m.cap('rows',len(rows)+1)
            x={i:z for I,(_,A) in zip(parts,rank) for i,z in zip(I,A)}
            rows.append((f,y,sum(r[0] for r in rank),t,tuple(x[i] for i in range(len(x)))))
    return mat,rows,pool
def ledger(C,a,M):
    bans=C.d['bans']
    need(nat(a['n'])==sum(z[0] for z in M.values()),'original count')
    hist=[]
    for f,k in sorted(M,key=lambda t:(sorted(t[0]),sorted(t[1]))):
        n,w,c=M[f,k]
        hist.append(dict(fail=sorted(f),cool=sorted(k),count=n,mass=str(w),cost=str(c)))
    cols=[]
    for y in sorted({()}|{tuple(sorted(k)) for f,k in M}):
        for b in [None]+bans:
            C.m.pay(len(M))
            V=[v for (F,K),v in M.items() if b not in F and K.isdisjoint(y)]
            cols.append(dict(ban=b,y=list(y),mass=str(sum((v[1] for v in V),Q(0))),
                             cost=str(min(v[2] for v in V)) if V else None))
    expected=cols if C.full=='full' else dict(groups=hist,format='FK6',bans=bans)
    need(blob(expected)==blob(a['audit']),'original ledger')
    return cols
def supports(eqs,h):
    # Vertex supports criterion from MEMORY5, independent elimination.
    covered=set()
    for k in range(1,h+1):
        for cols in combinations(range(h),k):
            if covered.issuperset(cols):continue
            M=[[Q(m>>i&1) for i in cols]+[b] for m,b in eqs.items()]
            for j in range(k):
                z=next((n for n in range(j,len(M)) if M[n][j]),None)
                if z is None:break
                M[j],M[z]=M[z],M[j]
                M[j]=[t/M[j][j] for t in M[j]]
                for n,row in enumerate(M):
                    if n!=j:M[n]=[a-row[j]*b for a,b in zip(row,M[j])]
            else:
                if all(row[-1]>0 for row in M[:k]) and all(not r[-1] for r in M[k:]):
                    covered.update(cols)
                    if len(covered)==h:return True
    return False
def witness(C,P,plan,A,cols):
    if plan is None:
        need(A==[],'negative archive');return
    fields(plan,'policy value bans rows assignment')
    d=C.d;price=cost(plan['value']);m=C.m
    need(str(price)==plan['value'] and (C.B is None or price<=C.B),'budget or price')
    need(plan['bans']==d['bans'] and type(A) is type(plan['rows']) is list and
         0<len(A)==len(plan['rows'])<=C.h,'plan header')
    need(len({blob(r) for r in A})==len(A),'identical rows')
    alljobs=set();R=[]
    for r,line in zip(plan['rows'],A):
        fields(r,'fail cool tasks x cost')
        need(type(line) is list and len(line)==len(C.leaves),'leaf count')
        H=[set() for _ in range(4)];p=Q(0)
        for (k,b),ids in zip(C.leaves,line):
            _,E,w,c=raw_leaf(k,b,ids)
            need(not E[0]&H[0],'exclusive use')
            for x,y in zip(H,E):x.update(y)
            p+=c
        need(H[0].issuperset(d.get('must',[])),'missing mandatory name')
        need(all(sorted(s)==r[t] for s,t in zip(H[1:],('fail','cool','tasks'))),'actual effects')
        need(str(p)==r['cost'] and num(r['x'])>0,'price/strict weight')
        alljobs.update(H[3])
        R.append((frozenset(H[1]),frozenset(H[2]),num(r['x']),p))
    for I,b in d.get('limits',[]):
        need(len({blob([r[i] for i in I]) for r in A})<=b,'projection')
    jobs=plan['assignment']
    need(type(jobs) is dict and jobs.keys()==alljobs and all(p in d['eligible'][t] for t,p in jobs.items()),'common qualification')
    for p,n in Counter(jobs.values()).items():need(n<=d['pools'][p],'capacity')
    for z in cols:
        good=[(v,p) for F,K,v,p in R if K.isdisjoint(z['y']) and z['ban'] not in F]
        need(sum((v for v,p in good),Q(0))==num(z['mass']) and
             min((p for v,p in good),default=None)==(num(z['cost']) if z['cost'] is not None else None),'ledger mismatch')
    m.pay(C.area*len(R))
    Review(C.rule,R,P,C.mode,m).actual(plan['policy'],price)
    return len(R),price
def exclude(C,P,value,rows,pool,cols):
    m=C.m;D=C.d;seen=set()
    final=value[0] if value else min(C.h,len(rows))
    for h in reversed(range(1,final+1)):
        strict=bool(value and value[0]==h);limit=value[1] if strict else C.B
        for group in combinations(reversed(rows),h):
            m.pay(1,'trials')
            if C.R==1 and len(set(z[:2] for z in group))!=h:continue
            if any(len({tuple(x[-1][j] for j in I) for x in group})>b for I,b in D.get('limits',[])):continue
            key=tuple(z[:3] for z in group)
            if key in seen:continue
            T=O.union(*(r[3] for r in group))
            if T not in pool:pool[T]=feasible(C,T)
            if not pool[T]:continue
            seen.add(key);eq={}
            for z in reversed(cols):
                pos=[i for i,(f,k,p) in enumerate(key) if not k.intersection(z['y']) and z['ban'] not in f]
                if (str(min(key[i][2] for i in pos)) if pos else None)!=z['cost']:break
                mask=sum(1<<i for i in pos)
                if eq.setdefault(mask,num(z['mass']))!=num(z['mass']):break
            else:
                m.pay((1<<h)-1)
                if not supports(eq,h):continue
                R=[(f,k,None,v) for f,k,v in key]
                m.pay(1,'controllers');m.pay(C.area*h)
                need(not Review(C.rule,R,P,C.mode,m).beats(limit,strict),'counterstrategy or shorter table')
def independent(raw,a,p,limits=None,service=None):
    m=Budget(limits);C=Contract(raw,m)
    checked(a);checked(p)
    m.cap('bits',bits(raw)+bits(a)+bits(p)+(bits(service) if service is not None else 0))
    m.cap('proof_bits',bits(p));m.cap('packet_bits',bits(p))
    fields(a,'n audit archive plan'+(' memory' if C.minimum else ''))
    fields(p,'format input answer front profiles')
    need(p['format']=='LONGRUN6/1' and p['input']==digest(raw) and p['answer']==digest(a),'binding')
    M,rows,pool=reverse(C,p['front']);cols=ledger(C,a,M)
    ports=C.ports();proof=p['profiles']
    need(type(proof) is list and len(proof)==len(ports),'profile cover')
    best=None;winner=None;summary=[]
    for j,(P,T) in enumerate(zip(ports,proof)):
        if T=='answer':T=[a['plan'],a['archive']]
        need(type(T) is list and len(T)==2,'profile evidence')
        value=witness(C,P,*T,cols)
        exclude(C,P,value,rows,pool,cols)
        summary.append(dict(sizes=list(P.sizes),result=[value[0],str(value[1])] if value else None))
        if value and (best is None or value<best):best=value;winner=j
    need([j for j,t in enumerate(proof) if t=='answer']==([winner] if best else []),'selection')
    if not best:need(a['plan'] is None and a['archive']==[],'no plan')
    need(blob(a)==blob(finish(C,a['n'],a['audit'],a['plan'],a['archive'],summary)),'profile report')
    if service is not None:
        checked(service)
        q=[]
        for z in C.Q:
            ref=next(t for t in cols if set(t['y'])==set(z.get('y',[])) and t['ban']==z.get('ban'))
            j=None
            if best and ref['cost'] is not None:
                j=next(i for i,x in enumerate(a['plan']['rows']) if ref['ban'] not in x['fail']
                   and set(ref['y']).isdisjoint(x['cool']) and x['cost']==ref['cost'])
            q.append([ref['mass'],ref['cost'],j])
        A=a['archive']
        restored=A if C.rec=='all' or not A else [A[i] for i in C.rec]
        need(blob(service)==blob(dict(queries=q,recover=restored)),'service')
    else:
        for z in C.Q:need(any(set(t['y'])==set(z.get('y',[])) for t in cols),'unknown history')
        if best and C.rec!='all':need(all(i<best[0] for i in C.rec),'recovery')
    return m.report()
def check(raw,a,p,*,limits=None,service=None):
    try:return independent(raw,a,p,limits,service)
    except schema.Limit as e:raise Limit(str(e)) from e
    except (Limit,Inconclusive,MemoryError,RecursionError):raise
    except Exception as e:raise Rejected(str(e)) from e
def verify_all(raw,a,p,*,limits=None,service=None):
    check(raw,a,p,limits=limits,service=service)
    return True
def verify_service(raw,a,p,service,*,limits=None):
    if type(service) is not dict:raise Rejected('missing service')
    return verify_all(raw,a,p,service=service,limits=limits)
def receive(raw,a,packet,base=None,*,limits=None):
    return verify_all(raw,a,packet,limits=limits)
