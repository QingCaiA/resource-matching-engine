"""Structure inferred from raw bytes. Certificates describe a sufficient decomposition."""
from collections import defaultdict
from math import lcm
from .wire import original,require,group,Limit
from .syntax import num,need,blob
from hashlib import sha256

LIMITS=dict(states=1000000, transitions=12000000, branches=500000, networks=20000,
            bits=160000000, extras=12, days=25, demands=120, channels=200, arcs=12000, tasks=600)
class Budget:
    def __init__(self,limits):
        self.limits=LIMITS.copy()
        if limits is not None:
            need(type(limits)==dict and limits.keys()<=LIMITS.keys() and
                 all(type(v)==int and v>=0 for v in limits.values()),'limits')
            self.limits.update(limits)
        self.c=defaultdict(int)
    def charge(self,k,n=1):
        self.c[k]+=n
        if self.c[k]>self.limits[k]: raise Limit(k+' exceeded')

def decode(x,M):
    if type(x)==dict and 'domain' not in x and 'kind' not in x and 'arcs' in x and 'demands' in x:
        x=dict(x,domain='paths')
    require(type(x)==dict and (x.get('kind')=='pivot-v1' or
            (x.get('domain')=='paths' and 'rule' in x)),'finite paths or pivot-v1')
    d=original(x)
    require(len(d['bans'])==2 and not d.get('must'),'two bans, no required channel')
    D=d['demands']
    require(len(set(v for e in D for v in e))==2*len(D),'isolated endpoints')
    ids={tuple(pair):i for i,pair in enumerate(D)}
    rows=[[] for _ in D]
    for a in d['arcs']:
        t=a['src'],a['dst']
        require(t in ids and a.get('channel') and not a.get('cool'),'direct channels without cooldown')
        rows[ids[t]].append(a)
    for k,v in [('days',len(d['rule']['layers'])),('arcs',len(d['arcs'])),('demands',len(D)),
                ('channels',len({a['channel'] for a in d['arcs']})),('tasks',len(d['eligible']))]:
        M.charge(k,v)
    return d,rows

def discover(d,rows):
    unit={i for I,b in d.get('limits',[]) if b==1 for i in I}
    K=[i for i,R in enumerate(rows) if (i in unit or len(R)<=1) and
       len({group(a,d['bans']) for a in R})<=1]
    occurs=defaultdict(set); at=defaultdict(set)
    for a in d['arcs']:
        at[a['channel']].add(a['id'])
        for t in a.get('tasks',[]): occurs[t].add(a['id'])
    core=set()
    for R in rows:
        if R: core.update(set.intersection(*(set(a.get('tasks',[])) for a in R)))
    owner={frozenset(A):j for j,A in at.items()}; private={}
    for t in sorted(occurs.keys()-core):
        j=owner.get(frozenset(occurs[t]))
        if j is not None and j not in private: private[j]=t
    return dict(locked=K,private=private,fixed=sorted(core),
                extra=sorted(occurs.keys()-core-set(private.values())))

def certify_shape(d,rows,L):
    # Check the claimed decomposition by scanning the original incidences anew.
    need(type(L)==dict and L.keys()=={'locked','private','fixed','extra'},'shape fields')
    K=L['locked']; P=L['private']; F=L['fixed']; E=L['extra']
    need(type(K)==list and all(type(i)==int and 0<=i<len(rows) for i in K)
         and sorted(set(K))==K,'locked list')
    for i in K:
        need(len(rows[i])<=1 or any(i in J and b==1 for J,b in d.get('limits',[])),'not locked')
        need(len({frozenset(a.get('fail',[])) for a in rows[i]})<=1,'failure varies in core')
    need(type(P)==dict and type(E)==type(F)==list and P.keys()<={a['channel'] for a in d['arcs']},'partition')
    alljobs=F+E+list(P.values())
    need(all(type(t)==str for t in alljobs) and len(alljobs)==len(set(alljobs)) and
         set(alljobs)=={t for a in d['arcs'] for t in a.get('tasks',[])},'task coverage')
    for t in F:
        need(any(R and all(t in a.get('tasks',[]) for a in R) for R in rows),'not fixed')
    for j,t in P.items():
        need(all((a['channel']==j)==(t in a.get('tasks',[])) for a in d['arcs']),'private emission')

class Instance:
    def __init__(self,d,rows,L,M):
        self.d=d; self.rows=rows; self.L=L; self.M=M
        self.E=L['extra']; self.P=L['private']; self.K=L['locked']
        self.V=[i for i in range(len(rows)) if i not in self.K]
        M.charge('extras',len(self.E))
        self.people=sorted({a['channel'] for a in d['arcs']})
        self.cost=lcm(*(num(a['cost']).denominator for a in d['arcs']))
        self.weight=lcm(*(num(a['weight']).denominator for a in d['arcs']))
        self.info={}
        extra={t:1<<i for i,t in enumerate(self.E)}
        for a in d['arcs']:
            self.info[a['id']]=(a['channel'],group(a,d['bans']),int(num(a['cost'])*self.cost),
                               sum(extra.get(t,0) for t in a.get('tasks',[])),int(num(a['weight'])*self.weight))
        self.known=0
        for i in self.K:
            if rows[i]: self.known |= self.info[rows[i][0]['id']][1]
        self.paid=range(1<<len(self.E))
        # Special single-day protocol. In the blind case the price of class 0
        # is the sole secondary objective. Detect quoted variation, never names.
        r=d['rule']; init=[r['layers'][0][j] for j in r['initial']]
        plain=(len(r['layers'])==1 and len(init)==2 and {s['ban'] for s in init}==set(d['bans']) and
               all(s['edges'] and all(not e.get('cool') and 'fail' not in e and not num(e.get('fee',0))
                   for e in s['edges']) for s in init))
        different=any(len({self.info[a['id']][1:3] for a in rows[i]})>
                      len({self.info[a['id']][1] for a in rows[i]}) for i in self.V)
        self.lex=plain and different
        self.blind=len({s['obs'] for s in init})==1
        self.radius=sum(max((abs(self.info[a['id']][2]) for a in R),default=0) for R in rows)
    def jobs(self,e):
        return self.L['fixed']+[t for j,t in enumerate(self.E) if e>>j&1]
    def estimates(self):
        types=[len({self.info[a['id']][1:3] for a in self.rows[i]}) for i in self.V]
        return dict(method='identity5',shape=self.L,variable=self.V,quotes=types,
                    pricing='witness' if self.lex else 'profile',
                    masks=len(self.paid),people=len(self.people),days=len(self.d['rule']['layers']),
                    eligibility_types=len({tuple(sorted(self.d['eligible'][t])) for t in self.P.values()}))

def digest(d): return sha256(blob(d)).hexdigest()

def network(C,slots,e):
    # Standard integral network. Node and arc order are part of the proof protocol.
    pools=sorted(C.d['pools']); jobs=C.jobs(e)
    k=len(slots); n=len(C.people); need_n=k+len(jobs)
    ch={j:1+need_n+i for i,j in enumerate(C.people)}
    off=1+need_n+2*n
    station={s:off+i for i,s in enumerate(pools)}
    sink=off+len(pools); edges=[]
    def link(u,v,c=1,w=0): edges.append((u,v,c,w))
    for b in range(1,need_n+1): link(0,b)
    for b,row in enumerate(slots,1):
        for j,w in sorted(row.items()): link(b,ch[j],1,w)
    for j,v in ch.items():
        link(v,v+n)
        if j in C.P:
            for s in sorted(C.d['eligible'][C.P[j]]): link(v+n,station[s])
        else: link(v+n,sink)
    for b,t in enumerate(jobs,k+1):
        for s in sorted(C.d['eligible'][t]): link(b,station[s])
    for s,v in station.items(): link(v,sink,min(need_n,C.d['pools'][s]))
    return sink,need_n,edges

