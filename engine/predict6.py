"""Bounded local forecast. No table, game, price or joint enumeration."""
from collections import Counter,defaultdict,deque
from math import comb,perm
from functools import lru_cache
from time import perf_counter_ns as tick
import c6base as E
from control5.hz_common import Limit
from core5.uc_contract import need
from shape6 import structural,game

SAT=10**24
def clip(x): return min(x,SAT)
def symbols(a):
    if a.get('channel') is not None: yield 'u',a['channel']
    for k in ('cool','fail','tasks'):
        for x in a.get(k,[]):yield k,x
def reach(s,A):
    q=[s];seen={s}
    for v in q:
        for w in A[v]:
            if w not in seen:seen.add(w);q.append(w)
    return seen

class Corridor:
    def __init__(self,arcs,s,t,pay):
        self.s=s;self.t=t
        adj=defaultdict(list);rev=defaultdict(list)
        for e in arcs:
            adj[e['src']].append(e['dst']);rev[e['dst']].append(e['src'])
        V=reach(s,adj)&reach(t,rev)
        pay(len(V)+len(arcs))
        self.graph=G=defaultdict(list)
        self.names=names=set()
        for e in arcs:
            if e['src'] in V and e['dst'] in V:
                names.update(symbols(e));G[e['src']].append(e)
        self.U={x for k,x in names if k=='u'}
        if len(self.U)*len(V)>64000000:raise Limit('private bitsets')
        # Reachable-channel union, over walks (also safe with cycles).
        key={x:i for i,x in enumerate(sorted(self.U))}
        live=defaultdict(int); work=deque(sorted(V));pending=set(V);self.bad=set()
        while work:
            u=work.popleft();pending.remove(u)
            pay(1+len(G[u]))
            for e in G[u]:
                m=live[u];v=e['dst'];c=e.get('channel')
                if c is not None:
                    b=1<<key[c]
                    if m&b:self.bad.add(c)
                    m|=b
                if m&~live[v]:
                    live[v]|=m
                    if v not in pending:work.append(v);pending.add(v)
        # Detect DAG; need SCC data only for a cyclic corridor.
        ind=Counter(e['dst'] for L in G.values() for e in L)
        order=[v for v in V if not ind[v]]
        for u in order:
            for e in G[u]:
                v=e['dst'];ind[v]-=1
                if not ind[v]:order.append(v)
        self.dag=len(order)==len(V)
        if self.dag:
            self.rank={v:j for j,v in enumerate(order)}
            self.block={v:{v} for v in V}
        else:
            pay(len(V)*(len(V)+len(arcs)))
            self.rank={};self.block={}
            for u in V:
                a=reach(u,adj)&V;b=reach(u,rev)&V
                self.block[u]=a&b;self.rank[u]=len(b-a)
        self.scc=max(map(len,self.block.values()),default=0)
    def counts(self,drop,pay):
        # Saturate multiplicities at the arity gate, never truncate the effect keys.
        if not self.rank:return []
        if self.scc>18 or len(self.names)-len(self.U&drop)>18:return None
        keep={x for x in self.names if x[0]!='u' or x[1] not in drop}
        bit={x:1<<j for j,x in enumerate(sorted(keep))}
        dp=[{} for _ in range(len(self.rank)+1)]
        dp[1][self.s,frozenset([self.s]),0]=1
        done=Counter()
        for j,B in enumerate(dp):
            for (u,seen,m),n in B.items():
                if u==self.t:
                    done[m]=min(6,done[m]+n);continue
                pay(1+len(self.graph[u]))
                for e in self.graph[u]:
                    v=e['dst'];c=e.get('channel')
                    if v in seen:continue
                    z=m
                    if c is not None and c not in drop and m&bit['u',c]:continue
                    for p in symbols(e):
                        if p[0]!='u' or p[1] not in drop:z|=bit[p]
                    now=(seen&self.block[v])|{v}
                    i=self.rank[v]+len(now)
                    need(i>j,'local rank')
                    D=dp[i]; k=(v,now,z)
                    D[k]=min(6,D.get(k,0)+n)
            B.clear()
        return list(done.values())

@lru_cache(maxsize=64)
def S(h,k):
    if not h:return int(k==0)
    return 0 if k<=0 or k>h else S(h-1,k-1)+k*S(h-1,k)
def ways(n,h,b,anchor):
    ks=range(1,min(n,h,b)+1)
    return sum(comb(n,k)*comb(h-1,k-1) if anchor else perm(n,k)*S(h,k) for k in ks)
def reduce_groups(groups,h,card,pay):
    active={};why=[]
    for j,(I,b) in enumerate(groups):
        if b>=h:why.append([j,'H']);continue
        A=frozenset(i for i in I if card[i]!=1)
        if not A and b>=1:why.append([j,'constant']);continue
        active[j]=(A or frozenset(I),b)
    if len(active)>512:raise Limit('projection proof')
    for j in list(active):
        A,b=active[j];left=set(A);val=1;cover=[]
        for k,(T,c) in sorted(active.items(),key=lambda p:(not A<=p[1][0],p[1][1],-len(p[1][0]),p[0])):
            pay(1)
            if k!=j and T&left and val*c<=b:
                left-=T;val*=c;cover.append(k)
                if not left:break
        if all(card[i] is not None for i in left):
            for i in left:val=min(h+1,val*card[i])
            if val<=b:
                del active[j];why.append([j,'cover',cover,sorted(left)])
    return [[sorted(A),b] for A,b in active.values()],why
def tree(xs):
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return [tree(xs[:m]),tree(xs[m:])]
def remap(t,inv):
    if type(t)==int:return inv[t]
    return [remap(v,inv) for v in t]
def envelope(t,L,h,anchor,G):
    caps=[h]*len(L)
    for I,b in G:
        for i in I:caps[i]=min(b,caps[i])
    leaves=[ways(n,h,b,i==anchor) for i,(n,b) in enumerate(zip(L,caps))]
    joins=0
    def visit(x):
        nonlocal joins
        if type(x)==int:return clip(leaves[x])
        v=clip(visit(x[0])*visit(x[1]));joins=clip(joins+v)
        return v
    root=visit(t)
    return dict(h=h,raw_loops=clip(sum(n**h for n in L)),leaf=clip(sum(leaves)),
                joins=joins,root=root,records=clip(sum(leaves)+joins))

def plan(d,r,pay):
    D=d['demands'];N=len(D)
    if N>512 or len(d['arcs'])*N>350000:raise Limit('corridor budget')
    C=[Corridor(d['arcs'],s,t,pay) for s,t in D]
    carriers=Counter(x for L in C for x in L.U)
    bad=set(d.get('must',[])).union(*(L.bad for L in C))
    drop={x for x in carriers if carriers[x]==1 and x not in bad}
    pre=[len(L.names) for L in C]
    post=[len(L.names)-len(L.U&drop) for L in C]
    port=E.cw.parse(r.get('memory'));clones=bool(port and port.clones)
    hs=range(1,min(6,d['H'])+1)
    K=[L.counts(drop,pay) for L in C]
    def menu(V,l,h):
        if V is None:return (h if clones else 1)*(1<<min(l,80))
        return sum(min(h,x) for x in V) if clones else len(V)
    M=[[menu(V,l,h) for V,l in zip(K,post)] for h in hs]
    card=[sum(V) if V is not None and max(V,default=0)<6 else None for V in K]
    G=d.get('limits',[]);red,why=reduce_groups(G,d['H'],card,pay)
    T=d.get('tree')
    if T is None:T=tree(list(range(N)))
    single=[g for g in red if len(g[0])==1]
    # Optimize a product bound for the actual loops, preserving the join tree.
    def score(i):
        pay(len(hs)*(N+len(single)))
        levels=[envelope(T,L,h,i,single) for h,L in zip(hs,M)]
        return (sum(q['records'] for q in levels),sum(q['root'] for q in levels),
                -sum(L[i] for L in M),i)
    score0=min(score(i) for i in range(N))
    a=score0[-1]
    order=[a]+[i for i in range(N) if i!=a]
    inv={i:j for j,i in enumerate(order)}
    arcs=[]
    for z in d['arcs']:
        if z.get('channel') in drop:z=z.copy();z.pop('channel')
        arcs.append(z)
    path=dict(d,demands=[D[i] for i in order],arcs=arcs,tree=remap(T,inv),
              limits=[[sorted(inv[i] for i in I),b] for I,b in red])
    # Do not compile the exponential old menus. Local alphabet gives an outer bound.
    preK=[V if not L.U&drop else L.counts(set(),pay) if l<=12 else None
          for L,l,V in zip(C,pre,K)]
    preM=[[menu(V,l,h) for V,l in zip(preK,pre)] for h in hs]
    def view(letters,menus,levels):
        return dict(letters=letters,menus=menus,levels=levels,peak=max(letters,default=0))
    oldsingle=[g for g in G if len(g[0])==1]
    after=[envelope(T,L,h,a,single) for h,L in zip(hs,M)]
    joint=structural(T,M,a,red,pay)
    base_joint=structural(T,preM,0,G,pay)
    control=[game(d['rule'],port,h) for h in hs] if port and r.get('mode','finite')=='finite' else []
    pay(len(control)*sum(map(len,d['rule']['layers'])))
    quote=dict(order=order,clones=clones,removed=sorted(drop),eliminated=why,
               dag=[L.dag for L in C],scc=[L.scc for L in C],caps=path['limits'],
               before=view(pre,preM,[envelope(T,L,h,0,oldsingle) for h,L in zip(hs,preM)]),
               after=view([post[i] for i in order],[[L[i] for i in order] for L in M],after),
               early_cap=[envelope(T,L,h,a,red) for h,L in zip(hs,M)],
               unchanged_anchor=[envelope(T,L,h,0,single) for h,L in zip(hs,M)],
               anchor_score=list(score0),saturation=SAT,joint=joint,old_joint=base_joint,per_game=control,
               exact_before=[V is not None for V in preK],
               exact_after=[K[i] is not None for i in order],
               paths_capped=[None if V is None else min(6,sum(V)) for V in K],
               alphabet_gate='limit' if max(post)>18 else 'pass')
    return path,quote

class Prepared:
    def __init__(self,raw,limits=None,front=None,reading=None):
        t=tick()
        E.Meter(limits).check('bits',E.size(raw))
        src,rule,r=reading if reading is not None else E.unpack(raw)
        if not E.special(dict(src,rule=rule),r):raise E.Unsupported('ordinary request')
        if limits and 'days' in limits:E.Meter(limits).peak('days',len(rule['layers']))
        self.r=r;self.cost=0
        def pay(n):
            self.cost+=n
            if self.cost>800000:raise Limit('bounded preflight >800000')
        times=dict(read=tick()-t);u=tick()
        if front is None:
            from core5.source.build import prove
            s=E.stars(src); f=prove(s if s is not None else src)
            front=f if s is None else dict(format='star5',inner=f)
        times['proof']=tick()-u;u=tick()
        self.front=front
        self.source,self.f,self.original=E.decode(src,rule,front)
        pay(len(self.original['arcs'])+sum(len(L) for c in self.f.get('cuts',[]) if c for L in c['layers']))
        times['decode']=tick()-u;u=tick()
        self.path,q=plan(self.original,r,pay)
        self.order=q['order'];times['predict']=tick()-u
        self.quote=dict(q,status='ready',route='period',charged=self.cost,ns=times,
                        limits=E.hz.Meter().cfg,arcs=len(self.path['arcs']),front_bits=E.size(front))
    def to_source(self,a):
        ar=[]
        for line in a['archive']:
            need(len(line)==len(self.order),'line')
            row=[None]*len(line)
            for i,key in enumerate(self.order):row[key]=line[i]
            ar.append(row)
        return E.translate(self.source,dict(a,archive=ar),self.f,True,prepared=self.original)
    def to_path(self,a):
        b=E.translate(self.source,a,self.f,prepared=self.original)
        b['archive']=[[line[i] for i in self.order] for line in b['archive']]
        return b
