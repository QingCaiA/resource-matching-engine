"""Forward selection by projection membership. No verifier imports."""
from collections import Counter,defaultdict
from itertools import combinations
from time import perf_counter_ns as now
from .wire import *
from .source.build import prove
from .hz_common import weights
from .synthesis import Game

Z=frozenset(); EMPTY=(Z,)*4
def symbols(k,b):
    if k=='options':
        for i,z in enumerate(b['options']):
            yield tuple(frozenset(z.get(u,())) for u in ('use','fail','cool','tasks')),num(z['cost']),num(z['weight'])
    elif k=='paths':
        for z in b['arcs']:
            yield (frozenset([z['channel']]) if z.get('channel') else Z,*(frozenset(z.get(u,())) for u in ('fail','cool','tasks'))),num(z['cost']),num(z['weight'])
    else:
        ports=set(b.get('slots',b.get('ports')))
        for name,a,t,c,w in b.get('offers',b.get('edges')):
            E=ports&{a,t};s=b.get('edge_signals',{}).get(name,{})
            L=[s]+[b.get('signals',{}).get(p,{}) for p in E]
            yield (frozenset(E.union(s.get('use',[]))),*(Z.union(*(v.get(u,()) for v in L)) for u in ('fail','cool','tasks'))),num(c),num(w)
def append(D,key,n,w,top,R):
    if key in D:
        k,b,T=D[key];n+=k;w+=b;top=sorted(T+top)[:R]
    D[key]=(n,w,top)
def leaf(k,cut,items,keep,R,m):
    D={}
    if k=='options':
        for j,((u,f,y,t),c,w) in enumerate(items):
            append(D,(u&keep,f,y,t),1,w,[(c,j)],R);m.pay(1,'steps')
        return D
    occ=Counter(v for (u,*_),c,w in items for v in u)
    A={(0,EMPTY):(1,Q(1),[(Q(0),0)])}
    for j,layer in enumerate(cut['layers']):
        B={};(U,F,Y,T),c,b=items[j];occ.subtract(U)
        gone={v for v in U if not occ[v] and v not in keep}
        m.pay(len(A),'states');m.cap('width',len(A))
        for (state,(u,f,y,t)),(n,w,L) in A.items():
            for take,dest in enumerate(layer[state]):
                m.pay(1,'steps')
                if dest<0 or take and U&u:continue
                key=((u|U)-gone,f|F,y|Y,t|T) if take else (u-gone,f,y,t)
                top=[(p+c,v|(1<<j)) for p,v in L] if take else L
                append(B,(dest,key),n,w*b if take else w,top,R)
        A=B
    for (v,e),(n,w,L) in A.items():
        if cut['final'][v]:append(D,e,n,w,L,R)
    return D
def dispatch(C,T):
    # Unit alternating paths, with at most |T| slots at any one pool.
    slots={};d=C.d
    def visit(t,seen):
        for p in d['eligible'][t]:
            for j in range(min(d['pools'][p],len(T))):
                C.m.pay();u=(p,j)
                if u in seen:continue
                seen.add(u)
                if u not in slots or visit(slots[u],seen):
                    slots[u]=t;return True
        return False
    if all(visit(t,set()) for t in sorted(T)):return {t:p for (p,_),t in slots.items()}
def restore(k,b,v):
    if k=='options':return b['options'][v]['ids']
    if k=='paths':
        edges={a['src']:a for j,a in enumerate(b['arcs']) if v>>j&1}
        x,t=b['demand'];L=[]
        while x!=t:
            a=edges.pop(x);x=a['dst'];L.append(a['id'])
        need(not edges,'broken chain');return L
    return [z[0] for j,z in enumerate(b.get('offers',b.get('edges'))) if v>>j&1]
def build(C,f):
    m=C.m; must=set(C.d.get('must',[]))
    allitems=[list(symbols(k,b)) for k,b in C.leaves]
    support=Counter(v for L in allitems for v in Z.union(*(e[0] for e,_,_ in L)))
    keep=must|{v for v,n in support.items() if n>1}
    blocks=[]
    for cell in C.cells:
        R=1 if cell[0] in C.lock else C.R
        A={EMPTY:(1,Q(1),[(Q(0),())])}
        for i in cell:
            L=leaf(C.leaves[i][0],f['cuts'][i],allitems[i],keep,R,m)
            B={};m.cap('width',len(L));m.pay(len(L),'states')
            for e,(n,w,T) in A.items():
                for h,(r,a,U) in L.items():
                    m.pay(1,'joins')
                    if e[0]&h[0]:continue
                    key=tuple(x|y for x,y in zip(e,h))
                    top=sorted((p+c,v+(j,)) for p,v in T for c,j in U)[:R]
                    append(B,key,n*r,w*a,top,R)
            A=B;m.cap('width',len(A))
        blocks.append(A)
    agg={};candidates=[];seats={}
    # Aggregate on genuine originals before discarding any physical row copies.
    def join(i,e,n,w,L):
        u,F,Y,T=e
        if i==len(blocks):
            if not must<=u:return
            if T not in seats:seats[T]=dispatch(C,T)
            if seats[T] is None:return
            s=min(v for v,_ in L)
            k,b,p=agg.get((F,Y),(0,Q(0),s));agg[F,Y]=n+k,b+w,min(s,p)
            for c,A in L:
                ids=[0]*len(C.leaves)
                for cell,vs in zip(C.cells,A):
                    for j,x in zip(cell,vs):ids[j]=x
                candidates.append((F,Y,c,T,tuple(ids)))
                m.cap('rows',len(candidates))
            return
        for h,(r,a,U) in blocks[i].items():
            m.pay(1,'joins')
            if h[0]&u:continue
            m.cap('rows',len(L)*len(U));m.pay(len(L)*len(U))
            join(i+1,tuple(x|y for x,y in zip(e,h)),n*r,w*a,[(p+c,v+(j,)) for p,v in L for c,j in U])
    join(0,EMPTY,1,Q(1),[(Q(0),())])
    return agg,candidates,seats
def audit(C,agg):
    hist=[dict(fail=sorted(f),cool=sorted(y),count=k,mass=str(w),cost=str(p)) for (f,y),(k,w,p) in agg.items()]
    hist.sort(key=lambda z:(z['fail'],z['cool']))
    cols=[];bans=C.d['bans']
    for Y in sorted({()}|{tuple(sorted(k)) for f,k in agg}):
        for ban in [None]+bans:
            C.m.pay(len(hist))
            w,c=column(hist,Y,ban)
            cols.append(dict(y=list(Y),ban=ban,mass=w,cost=c))
    return sum(z['count'] for z in hist),cols if C.full=='full' else dict(format='FK6',groups=hist,bans=bans),cols
def solve_profile(C,P,rows,cols,seats,stats):
    m=C.m; money={}; games={}; best=None; data=None
    for h in range(1,min(C.h,len(rows))+1):
        for A in combinations(rows,h):
            m.pay(1,'trials')
            if C.R==1 and len(set(x[:2] for x in A))<h:continue
            if any(len({tuple(r[4][i] for i in J) for r in A})>b for J,b in C.scopes):continue
            # Exposure and price are all the game sees, but row indices stay distinct.
            key=tuple(x[:3] for x in A)
            if key not in money:
                eq={}
                for z in cols:
                    mask=sum(1<<j for j,(f,k,v) in enumerate(key) if z['ban'] not in f and k.isdisjoint(z['y']))
                    c=min((x[2] for j,x in enumerate(key) if mask>>j&1),default=None)
                    if (str(c) if c is not None else None)!=z['cost']:break
                    w=num(z['mass'])
                    if eq.setdefault(mask,w)!=w:break
                else:
                    m.pay((1<<h)-1)
                    money[key]=weights(eq,h)
                money.setdefault(key,None)
            if money[key] is None:continue
            T=Z.union(*(x[3] for x in A))
            if T not in seats:seats[T]=dispatch(C,T)
            if seats[T] is None:continue
            if key not in games:
                m.pay(1,'controllers');m.pay(C.area*h)
                R=[dict(fail=list(f),cool=list(y),cost=str(c)) for f,y,c in key]
                G=Game(C.rule,R,P,C.mode,m)
                games[key]=G.solve()
                for tag,v in G.times.items():stats[tag]+=v
            v,pol=games[key]
            if v is None or C.B is not None and v>C.B:continue
            if best is None or v<best:
                best=v;data=(A,money[key],seats[T],pol)
        if data:return (h,best),data
    return None,None
def produce(C,ns,meta):
    t=now();m=C.m
    f=prove(C.src,front='frontier',limit=m.cfg['states'])
    ns['compile']=now()-t;t=now()
    agg,rows,seats=build(C,f)
    n,ledger,cols=audit(C,agg)
    for q in C.Q:need(any(set(z['y'])==set(q.get('y',[])) for z in cols),'unknown history')
    ns['index_and_rows']=now()-t;t=now()
    best=None;winner=None;summary=[];proof=[];stats=defaultdict(int);rest=0
    for P in C.ports():
        value,data=solve_profile(C,P,rows,cols,seats,stats)
        summary.append(dict(sizes=list(P.sizes),result=[value[0],str(value[1])] if value else None))
        start=now()
        plan=None;archive=[]
        if data:
            A,W,assignment,pol=data;R=[]
            for (F,Y,c,T,v),x in zip(A,W):
                R.append(dict(fail=sorted(F),cool=sorted(Y),cost=str(c),tasks=sorted(T),x=str(x)))
                archive.append([restore(k,b,j) for (k,b),j in zip(C.leaves,v)])
            plan=dict(value=str(value[1]),rows=R,bans=C.d['bans'],policy=pol,assignment=assignment)
        if value and (best is None or value<best):best=value;winner=len(proof)
        proof.append([plan,archive]);rest+=now()-start
    meta.update(game_ns=dict(stats),groups=len(agg),columns=len(cols),representatives=len(rows))
    ns['select_table_and_control']=now()-t-rest;ns['restore']=rest;t=now()
    plan,archive=proof[winner if best else 0]
    a=finish(C,n,ledger,plan,archive,summary)
    p=attach(C,a,f)
    if best:proof[winner]='answer'
    p['profiles']=proof
    ns['prove']=now()-t
    return a,p
