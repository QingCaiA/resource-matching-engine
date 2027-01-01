"""Cold verifier. Does not import the optimizer, profile search, or flow algorithm."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
from .syntax import need,num
from .model import Instance,decode,certify_shape,network,digest
from .decision import competitor
from .replay import inspect

def fits(d,tasks):
    # Hall on neighbourhood types. For many types construct an independent augmenting search.
    classes=Counter(tuple(sorted(d['eligible'][x])) for x in tasks)
    if len(classes)<=11:
        profiles=list(classes.items())
        for s in range(1,1<<len(classes)):
            neighbours=set(); count=0
            for i,(p,n) in enumerate(profiles):
                if s>>i&1:neighbours.update(p);count+=n
            if count>sum(d['pools'][p] for p in neighbours):return False
        return True
    at=defaultdict(set)
    for x in tasks:
        todo=[x]; path={x:None}; seen=set()
        for a in todo:
            for p in d['eligible'][a]:
                if p in seen: continue
                seen.add(p)
                if len(at[p])<d['pools'][p]:
                    while True:
                        at[p].add(a)
                        if a==x: break
                        b,p=path[a];at[p].remove(a);a=b
                    break
                for b in at[p]:
                    if b not in path:
                        path[b]=a,p;todo.append(b)
            else: continue
            break
        else:return False
    return True

def recompute(C):
    # Instead of sweeping channels, take demands in a sparse order.
    # Histograms of interchangeable channels determine the remaining multiplicities.
    groups=defaultdict(list); d=C.d
    columns={j:defaultdict(lambda:[0,0]) for j in C.people}
    for i,R in enumerate(C.rows):
        for a in R:
            j=a['channel']; F=frozenset(a.get('fail',[]))
            g=int(d['bans'][0] in F)+2*int(d['bans'][1] in F)
            mask=sum(1<<b for b,t in enumerate(C.E) if t in a.get('tasks',[]))
            v=columns[j][i,g,mask]
            v[0]+=1; v[1]+=int(Q(a['weight'])*C.weight)
    for j,A in columns.items():
        p=None if j not in C.P else tuple(sorted(d['eligible'][C.P[j]]))
        groups[p,tuple(sorted((k,tuple(x)) for k,x in A.items()))].append(j)
    C.M.c['channel_types']=len(groups)
    start=0; stride=1; offers=[[] for _ in C.rows]; counts=[]
    for (p,A),J in groups.items():
        k=len(J); start+=stride*k
        counts.append((stride,J,p))
        for (i,f,mask),(number,mass) in A:
            offers[i].append((stride,k+1,f,mask,number,mass))
        stride*=k+1
    old={(start,0,0):(1,1)}
    for R in sorted(offers,key=len):
        nxt={};ops=0
        for (state,f,u),(n,m) in old.items():
            for delta,b,g,v,c,w in R:
                a=state//delta%b
                if a:
                    key=state-delta,f|g,u|v
                    x,y=nxt.get(key,(0,0))
                    nxt[key]=x+c*a*n,y+w*a*m
                    ops+=1
        old=nxt
        C.M.charge('states',len(old));C.M.charge('transitions',ops)
    N=0;W=[0]*4; checked={}
    for (x,g,u),(n,m) in old.items():
        jobs=C.jobs(u)
        for s,J,p in counts:
            if p is not None:
                jobs.extend(C.P[j] for j in J[x//s%(1+len(J)):])
        key=tuple(sorted(Counter(tuple(sorted(d['eligible'][t])) for t in jobs).items()))
        if key not in checked: checked[key]=fits(d,jobs)
        if checked[key]: N+=n;W[g]+=m
    return N,[Q(w,C.weight**len(C.rows)) for w in W]

def check_flow(net,z):
    t,k,E=net
    need(type(z)==dict,'network record')
    if z.keys()=={'cut'}:
        A=z['cut']
        need(type(A)==list and all(type(i)==int and 0<=i<=t for i in A) and len(set(A))==len(A),'cut')
        A=set(A)
        need(0 in A and t not in A and sum(b for i,j,b,w in E if i in A and j not in A)<k,'cut capacity')
        return None
    need(z.keys()=={'flow','potential'},'proof keys')
    p=z['potential']
    need(type(p)==list and len(p)==t+1 and all(type(i)==int for i in p),'potential')
    F={}; netout=[0]*(t+1)
    need(type(z['flow'])==list,'flow')
    for row in z['flow']:
        need(type(row)==list and len(row)==2 and all(type(a)==int for a in row),'arc value')
        i,x=row
        need(i not in F and 0<=i<len(E) and 0<x<=E[i][2],'capacity')
        F[i]=x
    primal=0;lower=k*(p[t]-p[0])
    for i,(u,v,b,w) in enumerate(E):
        x=F.get(i,0);netout[u]+=x;netout[v]-=x;primal+=x*w
        lower+=b*min(0,w+p[u]-p[v])
    need(netout==[k]+[0]*(t-1)+[-k] and primal==lower,'balance or dual gap')
    return primal

class Review:
    def __init__(self,C,P):
        self.C=C;self.proofs=P;self.done={};self.seen=set()
    def bound(self,A,e):
        key=(tuple(tuple(sorted(r.items())) for r in A),e)
        if key not in self.done:
            self.C.M.charge('networks')
            net=network(self.C,A,e)
            name=digest(net);self.seen.add(name)
            need(name in self.proofs,'missing flow proof')
            self.done[key]=check_flow(net,self.proofs[name])
        return self.done[key]

def partitions(C,T,options):
    # Assign occurrences in increasing domain size, then renumber by first occurrence.
    v=len(C.V);h=len(T)
    L=[set(options[i][t]) for row in T for i,t in zip(C.V,row)]
    if len(C.K)>len(C.people):return
    order=sorted(range(len(L)),key=lambda x:len(L[x]))
    def build(pos,blocks):
        C.M.charge('branches')
        if pos==len(order):
            B=sorted(blocks,key=lambda b:min(b[0]))
            ix={a:i for i,(I,D) in enumerate(B) for a in I}
            for J,k in C.d.get('limits',[]):
                projections=set()
                for r in range(h):
                    key=tuple((ix[r*v+a],T[r][a]) for a,i in enumerate(C.V) if i in J)
                    projections.add(key)
                if len(projections)>k:return
            yield [dict.fromkeys(D,0) for I,D in B],[I for I,D in B]
            return
        j=order[pos]
        if len(C.K)+len(blocks)<len(C.people):
            yield from build(pos+1,blocks+[([j],L[j])])
        for a,(I,D) in enumerate(blocks):
            if all(z//v!=j//v for z in I) and D&L[j]:
                yield from build(pos+1,blocks[:a]+[(I+[j],D&L[j])]+blocks[a+1:])
    yield from build(0,[])

def exclude_witness(C,V,u,S,T,opts,locked,lows,a,h):
    if any(x is None for x in lows) or (C.blind and 0 not in S):return
    R=sum(max([abs(int(Q(t['cost'])*C.cost)) for t in A]+[0]) for A in C.rows)
    scale=1+2*R
    minimum=sum(lows)*C.cost*scale
    v=len(C.V)
    local=[]
    for row in T:
        for i,(f,_) in zip(C.V,row):
            ds=defaultdict(list)
            for arc in C.rows[i]:
                j,g,c,e,_=C.info[arc['id']]
                if f==g and e|u==u:ds[j].append(c)
            local.append({j:min(a0) for j,a0 in ds.items()})
    fixed=[{j:x*(3*scale+int(C.blind)) for j,x in A.items()} for A in locked]
    for free,members in partitions(C,T,opts):
        for empty,first,second in product(S,repeat=3):
            if first&1 or second&2:continue
            C.M.charge('branches')
            wt=Counter([empty,first,second])
            var=[]
            for D,I in zip(free,members):
                slot={}
                for j in D:
                    charge=Counter()
                    for z in I:charge[S[z//v]]+=local[z][j]
                    slot[j]=sum(wt[g]*charge[g] for g in S)*scale+(charge[0] if C.blind else 0)
                var.append(slot)
            out=V.bound(fixed+var,u)
            if out is None:continue
            rest=out-minimum
            need(rest>=-R,'below minima')
            if rest>R:continue
            fee=rest/C.cost if C.blind else max(lows[1:])
            if not C.blind:need(rest==0,'primary witness')
            if C.d.get('B') is not None and fee>Q(C.d['B']):continue
            need(h is not None and (h,Q(a['plan']['value']))<=(len(S),fee),'lex competitor')

def review(source,a,p,M):
    need(type(p)==dict and p.keys()=={'format','source','shape','networks'} and
         p['format']=='identity-flow/1' and p['source']==digest(source) and type(p['networks'])==dict,'source or format')
    d,rows=decode(source,M)
    certify_shape(d,rows,p['shape'])
    C=Instance(d,rows,p['shape'],M); V=Review(C,p['networks'])
    n,m=recompute(C)
    ledger={}; lows=[]
    for bit,b in zip((0,1,2),[None]+d['bans']):
        vals=[]
        for u in C.paid:
            A=[]
            for R in rows:
                slot=defaultdict(list)
                for arc in R:
                    j,f,c,e,_=C.info[arc['id']]
                    if e|u==u and b not in arc.get('fail',[]):slot[j].append(c)
                A.append({j:min(s) for j,s in slot.items()})
            x=V.bound(A,u)
            if x is not None:vals.append(x)
        w=sum(m[g] for g in range(4) if g&bit==0)
        low=Q(min(vals),C.cost) if vals else None
        need(bool(w)==bool(vals),'raw feasibility')
        ledger[frozenset(),b]=w,low;lows.append(low)
    inspect(d,a,n,ledger)
    h=len(a['archive']) if a['plan'] else None
    lo=-min(m[0],m[3]); hi=min(m[1],m[2])
    supports=set()
    for z in {lo,hi,(hi+lo)/2}:
        W=[m[0]+z,m[1]-z,m[2]-z,m[3]+z]
        S=tuple(i for i,x in enumerate(W) if x>0)
        if S and len(S)<=d['H']:supports.add(S)
    budget=[0]
    for u in C.paid if supports else ():
        opts=[]; locked=[]
        for i,R in enumerate(rows):
            B=defaultdict(set); fields=defaultdict(list)
            for a0 in R:
                j,g,c,b,w=C.info[a0['id']]
                if b&u==b: B[g,0 if C.lex else c].add(j); fields[j].append(c)
            opts.append(B)
            if i in C.K: locked.append({j:min(v) for j,v in fields.items()})
        catalogue=defaultdict(list)
        for q in product(*(opts[i] for i in C.V)):
            M.charge('branches')
            f=C.known
            for g,c in q:f|=g
            catalogue[f].append(q)
        for S in sorted(supports):
            for T in product(*(catalogue[g] for g in S)):
                M.charge('branches')
                if C.lex:
                    exclude_witness(C,V,u,S,T,opts,locked,lows,a,h)
                    continue
                offsets={g:Q(sum(t[1] for t in r),C.cost) for g,r in zip(S,T)}
                base=lows[0]-min(offsets.values())
                cost={g:base+r for g,r in offsets.items()}
                if [min((cost[g] for g in S if not g&b),default=None) for b in (0,1,2)]!=lows: continue
                feasible=False
                for free,_ in partitions(C,T,opts):
                    z=V.bound(locked+free,u)
                    if z is not None:
                        need(Q(z,C.cost)>=base,'below original minimum')
                        if Q(z,C.cost)==base: feasible=True
                if feasible and (h is None or len(S)<=h):
                    cap=Q(a['plan']['value']) if len(S)==h else (None if d.get('B') is None else Q(d['B']))
                    need(not competitor(d,cost,cap,len(S)==h,budget),'shorter or cheaper competitor')
    need(V.seen==V.proofs.keys(),'spurious network')
    return dict(ok=True,decision_states=budget[0],**M.c)

