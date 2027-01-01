"""CONFLICT chain grammar and payload mapping. No maximization or counting."""
from .wire import *
from collections import defaultdict
from itertools import combinations
from copy import deepcopy
from math import lcm
def require(x,why):
    if not x:raise Unsupported(why)
def identify(d):
    # Accept only the indicated exact subgrammar. Cover every arc, node and task.
    require(type(d)==dict and d.get('domain')=='paths','paths only')
    require(set(d)==set('domain arcs demands bans H eligible pools rule limits'.split())|({'B'} if 'B' in d else set()),'top')
    def names(l):
        require(type(l)==list and all(type(x)==str and x for x in l) and len(set(l))==len(l),'names')
        return l
    n=len(d['demands']);bans=names(d['bans']);dual=bool(bans)
    require(1<=n<=100 and len(bans) in (0,2) and type(d['H'])==int and d['H']==(2 if dual else 1),'arity')
    rule=d['rule'];layers=rule['layers']
    require(set(rule)=={'initial','layers'} and blob(rule['initial'])==blob(list(range(len(bans) or 1))) and len(layers)==1 and len(layers[0])==(len(bans) or 1),'days')
    observations=names([s['obs'] for s in layers[0]])
    for b,s in zip(bans or [None],layers[0]):
        require(blob(s)==blob(dict(obs=s['obs'],ban=b,edges=[dict(to=0)])),'information')
    eligible=d['eligible'];pools=d['pools'];require(type(eligible)==type(pools)==dict,'pools')
    if dual:
        require(len(pools)==1,'shared pool')
        pool=names(list(pools))[0];require(type(pools[pool])==int and n<=pools[pool]<=2*n,'seats')
        spare=pools[pool]-n
    else:require(not pools and not eligible,'base tasks');spare=0;pool=None
    arcs=d['arcs'];names([a['id'] for a in arcs]);by=defaultdict(list)
    for a in arcs:
        require(set('src dst id cost weight'.split())<=a.keys()<=set('src dst id cost weight tasks channel fail'.split()),'arc effect')
        names([a['src'],a['dst']]);by[a['src']].append(a)
        require(type(a['weight'])==int and a['weight']>0 and type(a['cost']) in (str,int) and str(a['cost'])==str(Q(a['cost'])),'numeric')
        if 'channel' in a:names([a['channel']])
    V=[str(i) for i in range(n)];seen=set();used=set();ports=defaultdict(list)
    paths=[];jobs=[];pivot=None;W=[];R=[]
    for i,pair in enumerate(d['demands']):
        u,v=names(pair);require(not {u,v}&seen and len(by[u])==2 and not by[v],'terminals')
        seen.update([u,v]);opts=sorted(by[u],key=lambda a:-Q(a['cost']))
        require(Q(opts[0]['cost'])==0 and opts[0]['weight']==1 and Q(opts[1]['cost'])<0,'objective')
        W.append(opts[1]['weight']);R.append(-Q(opts[1]['cost']))
        if any('fail' in a for a in opts):
            require(dual and pivot==None and [a.get('fail') for a in opts]==[[bans[1]],[bans[0]]],'complementary bans')
            pivot=V[i]
        words=[]
        for bit,a in enumerate(opts):
            if dual:
                (job,)=names(a['tasks']);require(eligible.get(job)==[pool],'eligibility');jobs.append(job)
            else:require('tasks' not in a,'base task')
            ids=[]
            while True:
                ids.append(a['id']);used.add(a['id'])
                if 'channel' in a:
                    require(bit,'empty choice uses a channel');ports[a['channel']].append(i)
                x=a['dst']
                if x==v:break
                require(x not in seen and len(by[x])==1,'chain')
                seen.add(x);a=by[x][0]
                require(Q(a['cost'])==0 and a['weight']==1 and not {'tasks','fail'}&a.keys(),'effect on tail')
            words.append(ids)
        paths.append(words)
    require(len(used)==len(arcs) and dual==(pivot!=None) and set(names(jobs))==set(eligible),'total cover')
    edges=[]
    for pair in ports.values():
        require(len(set(pair))==len(pair)==2,'one edge per resource')
        edges.append(sorted(pair))
    limits=d['limits'];require(type(limits)==list and len(limits)<=int(dual),'limits')
    lock=[]
    if limits:
        scope,k=limits[0];require(type(k)==int and k==1 and type(scope)==list and scope and all(type(i)==int and 0<=i<n for i in scope),'projection')
        lock=[V[i] for i in scope]
    den=lcm(*(q.denominator for q in R))
    g=dict(domain='conflict-1',ids=V,edges=[[V[i],V[j]] for i,j in sorted(edges)],reward=[int(q*den) for q in R],den=den,weight=W,pivot=pivot,lock=lock,spare=spare,B=d.get('B'))
    parse(g)
    _,t=convert(g)
    return g,(paths,t,dict(zip(['off','on'],bans)),dict(zip(['off','on'] if dual else ['go'],observations)),pool,dict(zip((w[0] for z in t for w in z),jobs)))
def map_answer(a,view,back=False):
    paths,t,bans,obs,pool,tasks=view
    if back:
        inv=lambda m:{v:k for k,v in m.items()}
        t,paths=paths,t;bans,obs,tasks=map(inv,[bans,obs,tasks]);pool='room'
    z=deepcopy(a)
    for c in z['audit']:
        if c['ban']!=None:c['ban']=bans[c['ban']]
    z['archive']=[[paths[i][t[i].index(word)] for i,word in enumerate(row)] for row in z['archive']]
    pl=z['plan']
    if pl:
        pl['bans']=[bans[b] for b in pl['bans']]
        pl['assignment']={tasks[e]:pool for e in pl['assignment']}
        for row in pl['rows']:
            row['tasks']=sorted(tasks[x] for x in row['tasks']);row['fail']=[bans[b] for b in row['fail']]
        pl['policy']['nodes']=[{obs[b]:v for b,v in node.items()} for node in pl['policy']['nodes']]
    return z
def layout(g,B):
    A,p,L=parse(g);V=range(len(A))
    require(p!=None and set(g['reward'])=={1} and g['den']==1 and set(g['weight'])=={1},'unit reward and mass, dual')
    require(B and len(B)<=16,'up to 16 blocks')
    need(type(B)==list and all(type(z)==list and len(z)==2 and all(type(l)==list and all(type(i)==int for i in l) for l in z) for z in B),'blocks')
    r=len(B[0][0]);require(r>=2 and all(len(O)==r and len(I)==r-1 for O,I in B),'block sizes')
    require(sorted(v for Z in B for side in Z for v in side)==list(V),'partition')
    home={v:j for j,Z in enumerate(B) for side in Z for v in side}
    graph=[set(positions(N)) for N in A];edges=[]
    for j,(O,I) in enumerate(B):
        require(all(graph[i]==set(O) for i in I),'inner')
        for i in O:
            extra=graph[i]-set(I)
            require(len(extra)<=1 and all(home[v]!=j for v in extra),'external matching')
            edges.extend((i,x) for x in extra if x>i)
    return r,home,edges,p,set(positions(L))
def answer(g,B,c,alpha,D,pair):
    n=sum(c);q=str(-alpha);d,t=convert(g)
    audit=[dict(y=[],ban=b,cost=q,mass=str(x)) for b,x in zip([None,'off','on'],[n,*c])]
    a=dict(n=n,audit=audit,archive=[],plan=None)
    if D==None or D>g['spare'] or g['B']!=None and -alpha>Q(g['B']):return a
    assign={};rows=[]
    for j,S in enumerate(pair):
        row=[w[int(i in S)] for i,w in enumerate(t)];a['archive'].append(row);jobs=sorted(w[0] for w in row)
        assign.update(dict.fromkeys(jobs,'room'))
        rows.append(dict(x=str(c[j]),cost=q,fail=[['on','off'][j]],tasks=jobs,cool=[]))
    a['plan']=dict(bans=['off','on'],value=q,assignment=assign,rows=rows,policy=dict(days=1,nodes=[{'off':[0,-1],'on':[1,-1]}]))
    return a
