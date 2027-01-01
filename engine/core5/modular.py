"""Producer only. Conditional support functions and a streaming proof planner."""
from itertools import combinations
from functools import lru_cache
from .uc_contract import blob,need
from .hidden import dot

def forced(game,cap):
    if game.T!=1 or not game.start or cap is None:return {}
    D={}
    for obs,offset,g in game.start:
        if len(game.nodes[g])!=1:continue
        (j,branches),=game.nodes[g].items()
        top=cap-offset-max(delta for _,delta,_ in branches)
        D[j]=min(D.get(j,top),top)
    return D

def directions(D,k):
    for i in sorted(D):
        yield tuple(int(j==i) for j in range(k))
    for i,j in combinations(sorted(D),2):
        for a,b in [(1,1),(1,2),(2,1),(1,3),(3,1)]:
            yield tuple(a*(l==i)+b*(l==j) for l in range(k))

def grid(G,axis,m):
    db={};cost=0
    for i in G.seq:
        T=db[i]={}
        for term in G.edges[i]:
            if term[0]=='L':
                c=term[3]
                T.setdefault(c[axis]%m,[]).append((c,))
                cost+=1
            else:
                u,v=term[1:]
                for x in db[u]:
                    for y in db[v]:
                        T.setdefault((x+y)%m,[]).append(((u,x),(v,y)))
                        cost+=1
        G.m('grid_entries',sum(map(len,T.values())))
    return db,cost

def plans(G,D,axis,m,checks,weight,brute=False):
    T,construction=grid(G,axis,m)
    R=sorted(T[G.root])
    full=sum(1<<r for r in R)
    bill={}
    live={(G.root,r):1<<r for r in R}
    histogram={}
    for i in reversed(G.seq):
        for z,alts in T[i].items():
            tag=live.get((i,z),0)
            histogram[tag]=histogram.get(tag,0)+len(alts)
            for e in alts:
                if len(e)==2:
                    for child in e:live[child]=live.get(child,0)|tag
    @lru_cache(None)
    def expand(mask):
        return mask.bit_count()+sum(w for t,w in histogram.items() if t&mask)
    dirs=[]
    for f in directions(D,G.k):
        b=sum(f[j]*v for j,v in D.items())
        for i in G.seq:
            for z,alts in T[i].items():
                bill[i,z]=min(dot(e[0],f) if len(e)==1 else bill[e[0]]+bill[e[1]] for e in alts)
        cover=sum(1<<r for r in R if bill[G.root,r]>b-f[axis]*((D[axis]-r)%m))
        if cover:dirs.append((list(f),cover))
        G.m('pilot_min_terms',construction)
    possible=0
    for _,hit in dirs:possible|=hit
    if possible!=full:return None
    # Plain vectors sweep survivors. Tagged vectors select an explicit subset.
    states=arcs=0
    def moves(S):
        for f,hit in dirs:
            A=hit&S
            if not A:continue
            yield S^A,f,expand(S)
            sub=A
            while sub:
                if sub!=S:yield S^sub,[sub,f],expand(sub)
                sub=(sub-1)&A
    @lru_cache(None)
    def dp(S):
        nonlocal states,arcs
        if not S:return 0,0,[]
        states+=1
        win=None
        for rest,cmd,t in moves(S):
            arcs+=1
            c,w,route=dp(rest)
            z=c+checks*t+weight*(1+len(blob(cmd)))
            if win is None or z<win[0]:win=(z,t+w,[cmd]+route)
        return win
    score,work,route=dp(full)
    G.m('order_arcs',arcs)
    if brute:
        def allseq(S):
            if not S:yield 0;return
            for rest,cmd,t in moves(S):
                for a in allseq(rest):yield a+checks*t+weight*(1+len(blob(cmd)))
        need(min(allseq(full))==score,'order enumeration')
    entry=[G.root,'mod',axis,m,route]
    counts=dict(build=construction,tests=work,terms=work+construction,classes=len(R),
                states=states,arcs=arcs,bytes=len(blob(entry)),
                incidence=sorted(histogram.items()),cuts=dirs)
    return checks*(construction+work)+weight*len(blob(entry)),entry,counts

def choose(G,game,cap,workload,*,exact=False,brute=False):
    checks,weight=workload
    D=forced(game,cap)
    if not D:return None,[]
    candidates=[];trace=[]
    for m in (1,2,3,4,5,7):
        for axis in sorted(D):
            if m==1 and axis!=min(D):continue
            p=plans(G,D,axis,m,checks,weight,brute)
            trace.append([axis,m,p[0] if p else None])
            if p:candidates.append(p)
        if candidates and not exact:break
    return (min(candidates,key=lambda z:z[0]) if candidates else None),trace

def pilot(G,game,cap):
    D=forced(game,cap)
    m=G.m
    log=dict(root=G.root,attempts=[],forced=sorted(D),modulus=None)
    if not D:return None,log
    terms=sum(map(len,G.edges.values()))
    nd=sum(1 for _ in directions(D,G.k))
    for mod in (1,2,3,4,5,7):
        if mod>m.limits['width']:break
        upper=terms*mod*mod
        steps=nd*(upper+(1<<mod)+3**mod)
        candidates=[]
        for axis in sorted(D):
            if mod==1 and axis!=min(D):continue
            if upper>m.limits['trials']-m.c['trials'] or steps>m.limits['steps']-m.c['steps']:
                log['reserve_stop']=mod
                break
            before=m.c['grid_entries'];work=m.c['pilot_min_terms']+m.c['order_arcs']
            p=plans(G,D,axis,mod,1,getattr(m,'proof_weight',1))
            used=m.c['grid_entries']-before
            checks=m.c['pilot_min_terms']+m.c['order_arcs']-work
            need(used<=upper and checks<=steps,'pilot reserve')
            m('trials',used);m('steps',checks)
            m.peak('width',mod)
            log['attempts'].append([axis,mod,used,checks,None if not p else p[0]])
            if p:candidates.append(p)
        if candidates:
            log['modulus']=mod
            return min(candidates,key=lambda p:p[0])[1],log
        if 'reserve_stop' in log:break
    return None,log
