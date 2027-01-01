"""Checks a certificate topologically. Does not import the optimizer."""
from .wire import *
def no_pair(g,A,p,L,records,z0,z1):
    # Independently grow connected vertex sets by size, with duplicate removal.
    n=len(A);allV=(1<<n)-1; marks=0
    layer={1<<p} if not L>>p&1 else set()
    for j in range(g['spare']):
        nxt=set()
        for S in layer:
            marks+=1
            if marks>100000:raise Limit('check connected sets')
            red=1<<p;blue=0;bound=0;cur=red
            while cur:
                k=cur.bit_length()-1;cur^=1<<k
                bound|=A[k];new=A[k]&S&~(red|blue)
                if red>>k&1:blue|=new
                else:red|=new
                cur|=new
            if any(A[i]&block for block in [red,blue] for i in positions(block)):continue
            x,y=(sum(g['reward'][i] for i in positions(b)) for b in [blue,red])
            if z0-x==z1-y:need(records[allV&~(bound|S)][2]<z0-x,'compatible optima exist')
            if j+1<g['spare']:
                for i in positions(bound&~(S|L)):nxt.add(S|(1<<i))
                if len(nxt)>100000:raise Limit('check neighborhood')
        layer=nxt
        if not layer:break
    return marks
def verify(g,a,pf):
    A,p,L=parse(g);n=len(A);U=(1<<n)-1;r=g['reward'];w=g['weight']
    need(set(pf)=={'format','nodes','source'} and pf['format']=='conflict-dag-1' and pf['source']==digest(g),'source')
    need(type(pf['nodes'])==list and len(pf['nodes'])<=100100,'proof size')
    visited={0:(1,1,0)}
    for row in pf['nodes']:
        need(type(row)==list and len(row)==5 and all(type(i)==int for i in row),'proof row')
        S,v,c,m,z=row;need(0<S<=U and S not in visited,'mask')
        if v<0:
            B=-v;need(B&S==B and B!=S and not any(A[i]&(S^B) for i in positions(B)),'factor')
            i,j,k=visited[B];u,b,f=visited[S^B];ref=(i*u,j*b,k+f)
        else:
            need(v<n and S>>v&1,'branch')
            H=S^(1<<v);i,j,k=visited[H];u,b,f=visited[H&~A[v]]
            ref=(i+u,j+w[v]*b,max(k,r[v]+f))
        need(ref==(c,m,z),'arithmetic');visited[S]=ref
    if p==None:led=[visited[U]]
    else:
        Z=U^(1<<p);i,j,k=visited[Z&~A[p]]
        led=[visited[Z],(i,j*w[p],k+r[p])]
    def price(z):return str(Q(-z,g['den']))
    def col(b,m,z):return dict(ban=b,y=[],mass=str(m),cost=price(z))
    audit=[col(None,sum(b[1] for b in led),max(b[2] for b in led))]
    audit.extend(col(b,m,z) for b,(_,m,z) in zip(('off','on') if p!=None else (),led))
    expected=dict(n=sum(b[0] for b in led),audit=audit,plan=None,archive=[])
    val=price(min(b[2] for b in led));over=g['B']!=None and Q(val)>Q(g['B'])
    if a['plan']==None:
        if not over:
            need(p!=None,'base feasible')
            no_pair(g,A,p,L,visited,led[0][2],led[1][2])
    else:
        need(not over and len(a['archive'])==len(led),'length or budget')
        policy={};rows=[];assignment={};bits=[]
        for j,(row,(_,mass,z)) in enumerate(zip(a['archive'],led)):
            S=0;tasks=[];original=[]
            for i,v in enumerate(g['ids']):
                bit=int(row[i][0]=='1@'+v);key=str(bit)+'@'+v
                if p!=None:tasks.append(key);assignment[key]='room'
                original.append([key]+[f'r{i}.{k+1}' for k in range(A[i].bit_count()*bit)])
                S|=bit<<i
            need(all(not A[i]&S for i in positions(S)) and sum(r[i] for i in positions(S))==z,'independent, optimal')
            need(p==None or S>>p&1==j,'condition')
            expected['archive'].append(original);bits.append(S)
            rows.append(dict(cost=price(z),x=str(mass),fail=[['on','off'][j]] if p!=None else [],cool=[],tasks=sorted(tasks)))
            policy[['off','on'][j] if p!=None else 'go']=[j,-1]
        if p!=None:need(not (bits[0]^bits[1])&L and len(assignment)<=n+g['spare'],'projection or union')
        expected['plan']=dict(bans=['off','on'] if p!=None else [],value=val,rows=rows,assignment=assignment,policy=dict(nodes=[policy],days=1))
    need(blob(a)==blob(expected),'noncanonical answer')
    return True

