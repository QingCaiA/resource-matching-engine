"""Exact incremental cover for DEFAULT5 control. No solver imports at check time."""
from collections import defaultdict
from types import SimpleNamespace
import json
from inc6_control5.hz_common import blob, fields, need, caps, static_data
from inc6_control5.hz_index import descriptor
from inc6_control5.wire import bind, oldmode, protocol, project


def reach(V,A):
    W=set(V)
    q=list(W)
    for x in q:
        for y in A.get(x,()):
            if y not in W:
                W.add(y)
                q.append(y)
    return W


def view(d):
    """Erase provably single-use private channels, and move an active leaf to the pivot."""
    A=defaultdict(set); B=defaultdict(set)
    for e in d['arcs']:
        A[e['src']].add(e['dst']); B[e['dst']].add(e['src'])
    seen=defaultdict(list)
    score=[]
    for i,(s,t) in enumerate(d['demands']):
        V=reach([s],A)&reach([t],B)
        rank=0
        for e in d['arcs']:
            if e['src'] not in V or e['dst'] not in V: continue
            if e.get('channel') is not None: seen[e['channel']].append((i,e['src'],e['dst']))
            rank+=int(any(e.get(k) for k in ('tasks','fail','cool')))
        score.append(rank)
    ignore=set()
    allowance=4000000
    for k,L in seen.items():
        if k in d.get('must',()) or len({x[0] for x in L})>1: continue
        if len(L)==1:
            ignore.add(k)
            continue
        allowance-=len(d['arcs'])
        if allowance<0: continue
        S={x[1] for x in L}
        if not S.intersection(reach([x[2] for x in L],A)): ignore.add(k)
    arcs=[]
    for e in d['arcs']:
        e=e.copy()
        if e.get('channel') in ignore: del e['channel']
        arcs.append(e)
    i=score.index(max(score)); I=list(range(len(score))); I[i],I[0]=I[0],I[i]
    def tree(t):
        return None if t is None else I[t] if type(t) is int else list(map(tree,t))
    D=dict(d,demands=[d['demands'][j] for j in I],arcs=arcs,
           limits=[[[I[j] for j in g],k] for g,k in d.get('limits',[])],tree=tree(d.get('tree')))
    return D,sorted(ignore),I


def remap(a,I):
    """Column transposition is its own inverse. Keep table row numbers fixed."""
    need(type(a['archive']) is list and
         all(type(row) is list and len(row)==len(I) for row in a['archive']), 'row arity')
    return dict(a, archive=[[row[j] for j in I] for row in a['archive']])


class ReverseIndex:
    """Independent point ledger. The third slot is unused by DEFAULT5.query."""
    def __init__(self,static,mon):
        from inc6_control5.raw_audit import reverse_leaves,_pins,_bisect
        from inc6_control5.hz_check import Cut
        d=view(static)[0]
        caps(d,mon)
        self.d=d
        self.mon=mon
        self.L=reverse_leaves(d)
        self.nodes=[]
        U,parts=_pins(d,self.L)
        E={x:s for part,s in parts for x in part}
        for x in d.get('must',[]): U.setdefault(x,set(range(len(self.L))))
        K=defaultdict(set)
        for i,L in enumerate(self.L):
            for _,_,k,_ in L:
                for x in k: K[x].add(i)
        self.sites=(U,{},K,E)
        self.root=Cut(self,d['tree'] if d.get('tree') is not None else _bisect(0,len(self.L)))
        self.alpha=frozenset(K)

    def _scan(self,yes,no,ban):
        if not yes<=self.alpha: return 0,None
        for v in self.nodes:
            def pairs():
                if v.children:
                    a,b=v.children
                    for x,(w,c) in a.reply.items():
                        for y,(u,p) in b.reply.items():
                            self.mon.pay()
                            if not x[0]&y[0]:
                                yield tuple(map(frozenset.union,x,y)),w*u,c+p
                else:
                    for row,(n,w,c) in self.L[v.ix].items():
                        if ban not in row[1] and row[2].isdisjoint(no): yield row,w,c
            table={}
            for row,w,c in pairs():
                self.mon.pay()
                if not yes&v.new[2]<=row[2]: continue
                key=v.group(row)
                if key is None: continue
                if key in table:
                    u,p=table[key]
                    w+=u
                    c=min(c,p)
                table[key]=w,c
            v.reply=table
        return next(iter(self.root.reply.values()),(0,None))

    def lookup(self,y=(),ban=None):
        from inc6_control5.hz_common import names
        y=frozenset(names(list(y)))
        need(ban is None or ban in self.d['bans'],'unknown ban')
        need(not y or self._scan(y,self.alpha-y,None)[0]>0,'unknown original history')
        w,c=self._scan(frozenset(),y,ban)
        return str(w),str(c) if c is not None else None,None


def verify_all(obj,a,p,*,report=None,**kw):
    from inc6_control5.checker import verify_all as cold
    if p.get('format')!='INC6/control':
        return cold(obj,a,p,report=report,**kw)
    fields(p,'format contract front proof pivot omitted')
    d,r,mode,P,full,_=protocol(obj,**kw)
    need(p['front'] is None and d['domain']=='paths','expected path compilation')
    project(d,mode)
    need(blob(p['contract'])==blob(bind(d,mode,P,full)),'INC6 memory contract')
    D,G,I=view(d)
    need(blob(G)==blob(p['omitted']) and type(p['pivot']) is int and p['pivot']==I[0],
         'INC6 memory transformation')
    b=remap(a,I)
    if not full:
        need(blob(a['audit'])==blob(descriptor(d)),'INC6 source ledger')
        b['audit']=descriptor(D)
    return cold(dict(problem=D,request=r),b,p['proof'],report=report,**kw)


class _Charge:
    """Replay logical charges even for hits to preserve the configured envelope."""
    def __init__(self,mon):
        self.mon=mon
        self.used=defaultdict(int)
        self.peak=defaultdict(int)
    def pay(self,n=1,k='work'):
        self.mon.pay(n,k)
        self.used[k]+=n
    def cap(self,k,n):
        self.mon.cap(k,n)
        self.peak[k]=max(self.peak[k],n)


class _Store:
    def __init__(self,mon,cache):
        self.mon=mon
        self.old,self.fresh=cache if cache is not None else ({},{})
        self.by=defaultdict(lambda:dict(hits=0,rebuilt=0,avoided=defaultdict(int)))
        self.avoided=defaultdict(int)
    def lookup(self,slot,key,create):
        report=self.by[slot[0]]
        record=self.fresh.get(slot,self.old.get(slot))
        if record is None or record[0]!=key:
            report['rebuilt']+=1
            met=_Charge(self.mon)
            value=create(met)
            record=(key,value,dict(met.used),dict(met.peak))
        else:
            report['hits']+=1
            _,value,used,peak=record
            for k,n in used.items():
                self.mon.pay(n,k)
                self.avoided[k]+=n
                report['avoided'][k]+=n
            for k,n in peak.items(): self.mon.cap(k,n)
        self.fresh[slot]=record
        return value
    def report(self):
        return dict(by=dict(self.by),avoided=dict(self.avoided),
                    actual={k:n-self.avoided[k] for k,n in self.mon.used.items()})


def _prepare(d,P,mon,store):
    from inc6_control5.compile_paths import routes, balanced, Problem
    from inc6_control5.hz_local import raw
    from inc6_core5.warm import key as corridor
    caps(d,mon)
    L=[store.lookup(('leaf',i),corridor(d,s,t),lambda m:routes(d,s,t)[0])
       for i,(s,t) in enumerate(d['demands'])]
    tree=d.get('tree')
    if tree is None: tree=balanced(list(range(len(L))))
    R=Problem(d,L,tree)
    R.clones=bool(P and P.clones)
    F,K,R.Bans,R.guards=static_data(d,L)
    for v in R.nodes:
        def here(A):
            return A<=v.I and (v.i is not None or (A&v.A.I and A&v.B.I))
        def parts(S):
            return (frozenset(x for x,A in S.items() if v.I&A and A-v.I),
                    frozenset(x for x,A in S.items() if here(A)))
        v.F,v.endF=parts(F)
        v.K,v.endK=parts(K)
        v.options=(None,*sorted(v.endF))
        jobs=sorted(x for x,S in R.scopes[1].items() if here(S))
        seats=tuple((x,tuple((k,d['pools'][k]) for k in sorted(d['eligible'][x]))) for x in jobs)
        v.fence=(v.i,v.U,v.E,v.must,v.F,v.K,v.endF,v.endK,seats)
        v.idx=tuple(sorted(v.I))
        leaf=v.i is not None
        if leaf:
            v.route=tuple((z,n,w,c) for z,(n,w,c,ids) in L[v.i].items())
            dep=tuple((z,n,w) for z,n,w,c in v.route)
        else:
            dep=((v.A.stats0,v.B.stats0),(v.A.stats2,v.B.stats2))
        def compute(m):
            return tuple(raw(v,x,(),None if leaf else dep[j],m) for j,x in enumerate((0,2)))
        v.stats0,v.stats2=store.lookup(('moments',v.idx),(v.fence,dep),compute)
    R.n=sum(w for (o,_,b,_),(w,_) in R.root.stats0 if o is not None and not b)
    R.square=sum(w for k,(w,_) in R.root.stats2)
    return R


def _cover(R,h,store):
    from inc6_control5.hz_local import tables
    for v in R.nodes:
        if v.i is not None:
            dep=(v.route,tuple((k,c) for k,c,ids in R.menu[v.i]))
        else:
            dep=tuple((q.J,tuple((k,c) for k,c,p in q.db)) for q in (v.A,v.B))
        key=(v.fence,v.J,tuple(v.test.items()),v is R.root,R.clones,R.Bans,R.guards,dep)
        def compute(m):
            # tables is post-order. A singleton visit uses the current child interfaces.
            proxy=SimpleNamespace(nodes=[v],root=R.root,menu=R.menu,
                                  Bans=R.Bans,guards=R.guards,clones=R.clones)
            tables(proxy,h,m)
            return tuple(v.db)
        v.db=store.lookup(('cover',h,v.idx),key,compute)
    return [[list(p) for k,c,p in v.db] for v in R.nodes]


def build(d,mode,P,full,mon,clock,queries,cache=None):
    """Compatible with control5.default.build, plus optional private (old,fresh) dictionaries."""
    from inc6_control5.hz_local import targets, recover, match, union
    from inc6_control5.hz_index import Index
    from inc6_control5.copies import menu
    from inc6_control5.synthesis import Game
    from inc6_control5.hz_play import optimize
    D,G,I=view(d)
    clock('control_view')
    store=_Store(mon,cache)
    R=_prepare(D,P,mon,store)
    clock('static_compile')
    a=dict(n=R.n,archive=[],plan=None,audit=None)
    levels=[];games=[];visits=0
    rule=blob([D['rule'],mode,P.wire() if P else None])
    for h in range(1,min(R.n,D['H'])+1):
        mon.cap('arity',h)
        R.menu=menu(R,h,mon)
        clock('row_identity')
        levels.append(_cover(R,h,store))
        clock('cover_with_pointers')
        best=None
        for key,C,ptr in R.root.db:
            x=targets(key[4],C,R.square)
            if x is None: continue
            clock('weights')
            arch,rows=recover(R,ptr,C,x)
            clock('candidate_recovery')
            desc=tuple((tuple(q['fail']),tuple(q['cool']),q['cost']) for q in rows)
            stats={'reused':True}
            def game(m):
                nonlocal stats
                if P:
                    g=Game(D['rule'],rows,P,mode,m)
                    v,policy=g.solve()
                    stats=dict(counts=dict(g.stats),phases_ns=dict(g.times))
                else:
                    v,policy,stats=optimize(D['rule'],rows,oldmode(mode),None,m)
                return v,blob(policy)
            v,packed=store.lookup(('game',desc),rule,game)
            games.append(stats);visits+=1
            clock('control')
            if v is None or R.bound is not None and v>R.bound or best is not None and v>=best:continue
            best=v; a['archive']=arch
            assignment=match(D,union(frozenset(x['tasks']) for x in rows))
            a['plan']=dict(rows=rows,bans=D['bans'],assignment=assignment,
                           policy=json.loads(packed),value=str(v))
            clock('assign')
        clock('weights')
        if best is not None:break
    idx=Index(D,mon,R) if full or queries else None
    a['audit']=idx.expand() if full else descriptor(d)
    a=remap(a,I)
    clock('history')
    inner=dict(format='MEMORY5/cover',contract=bind(D,mode,P,full),front=None,
               proof=dict(square=str(R.square),levels=levels))
    p=dict(format='INC6/control',contract=bind(d,mode,P,full),front=None,
           proof=inner,pivot=I[0],omitted=G)
    clock('cover_issue')
    return a,p,dict(controllers=games,visits=visits,copy_passes=len(levels) if R.clones else 0,
                    search=mon.report(),reuse=store.report(),pivot=I[0],omitted=len(G)),idx
