"""Counting DAG and three alternative joint strategies."""
from .wire import *
from functools import lru_cache
from time import perf_counter_ns as now
def generate(g,d,t,method,cp,m):
    start=now()
    A,p,L=parse(g);w=g['weight'];r=g['reward'];h=g['spare'];U=(1<<len(A))-1
    proof={};steps=[0,0];clock=m['ns']
    if method not in ('connected','product','cp'):raise Unsupported('method')
    clock['choose']=now()-start;start=now()
    def comp(M):
        q=M&-M;s=0
        while q:
            b=q&-q;q-=b;s|=b
            q|=A[b.bit_length()-1]&M&~s
        return s
    @lru_cache(None)
    def solve(M):
        if not M:return (1,1,0,0)
        if len(proof)>=100000:raise Limit('ledger states')
        part=comp(M)
        if part!=M:
            u,v,z,s=solve(part);a,b,c,k=solve(M^part)
            out=(u*a,v*b,z+c,s|k);code=-part
        else:
            i=max(positions(M),key=lambda j:(A[j]&M).bit_count())
            code=i;B=1<<i
            u,v,z,s=solve(M^B);a,b,c,k=solve(M&~(B|A[i]))
            c+=r[i];out=(u+a,v+b*w[i],z,s) if z>=c else (u+a,v+b*w[i],c,k|B)
        proof[M]=(code,*out[:3]);return out
    if p==None:led=[solve(U)]
    else:
        T=1<<p;M0=U^T;M1=M0&~A[p]
        n,q,z,k=solve(M1);led=[solve(M0),(n,q*w[p],z+r[p],k|T)]
    def col(b,x,z):return dict(y=[],ban=b,mass=str(x),cost=str(Q(-z,g['den'])))
    audit=[col(None,sum(a[1] for a in led),max(a[2] for a in led))]
    audit.extend(col(b,z[1],z[2]) for b,z in zip(d['bans'],led))
    a=dict(n=sum(z[0] for z in led),archive=[],audit=audit,plan=None)
    price=Q(-min(x[2] for x in led),g['den'])
    over=g['B']!=None and price>Q(g['B'])
    clock['ledger']=now()-start;start=now()
    def connected():
        if T&L or not h:return
        def extend(x,y,free,border,delta,rest):
            steps[0]+=1
            if steps[0]>100000:raise Limit('connected sets')
            if delta==led[1][2]-led[0][2]:
                common=solve(rest)
                if common[2]+sum(r[i] for i in positions(x))==led[0][2]:
                    return [x|common[3],y|common[3]]
            if (x|y).bit_count()>=h:return
            while border:
                b=border&-border;border-=b;free&=~b
                i=b.bit_length()-1;N=A[i]
                if N&x and N&y:continue
                left=bool(N&y)
                ans=extend(x|b if left else x,y if left else y|b,free,border|(free&N),
                           delta+(-1 if left else 1)*r[i],rest&~(N|b))
                if ans:return ans
        return extend(0,T,M0&~L,A[p]&~L,r[p],M1)
    def product():
        if T&L or not h:return
        def choices(M,i):
            b=1<<i
            if not b&M:return [(M,0)]
            z=solve(M)[2];out=[]
            if solve(M^b)[2]==z:out.append((M^b,0))
            F=M&~(A[i]|b)
            if solve(F)[2]+r[i]==z:out.append((F,b))
            return out
        @lru_cache(None)
        def pair(M,N,k):
            steps[1]+=1
            if steps[1]>100000:raise Limit('pair states')
            if M==N:return (solve(M)[3],)*2
            i=max(positions(M^N),key=lambda i:((M|N)&A[i]).bit_count())
            for a,x in choices(M,i):
                for b,y in choices(N,i):
                    if x!=y and (not k or L&(x|y)):continue
                    ans=pair(a,b,k-(x!=y))
                    if ans:return (x|ans[0],y|ans[1])
        z=pair(M0,M1,h-1);pair.cache_clear()
        if z:return [z[0],z[1]|T]
    def cpsat():
        model=cp.CpModel();X=[]
        for j,row in enumerate(led):
            x=[model.new_bool_var('') for _ in A];X.append(x)
            for i,N in enumerate(A):
                for v in positions(N&((1<<i)-1)):model.add_at_most_one(x[i],x[v])
            if p!=None:model.add(x[p]==j)
            model.add(sum(a*b for a,b in zip(r,x))==row[2])
        if p!=None:
            diff=[]
            for i,(x,y) in enumerate(zip(*X)):
                if L>>i&1:model.add(x==y)
                else:
                    z=model.new_bool_var('');model.add(x==y).only_enforce_if(z.Not());diff.append(z)
            model.add(sum(diff)<=h)
        solver=cp.CpSolver();solver.parameters.num_search_workers=1
        solver.parameters.random_seed=1;solver.parameters.max_time_in_seconds=2
        m['cp_build_ns']=now()-start
        status=solver.solve(model);m['cp']=dict(status=solver.status_name(status),branches=solver.num_branches,solver_wall=solver.wall_time)
        if status==cp.INFEASIBLE:return
        if status==cp.UNKNOWN:raise Limit('CP-SAT unknown')
        need(status in (cp.FEASIBLE,cp.OPTIMAL),'CP status')
        return [sum(solver.value(b)<<i for i,b in enumerate(x)) for x in X]
    def core():
        if over:return
        if method=='cp':return cpsat()
        if p==None:return [led[0][3]]
        return connected() if method=='connected' else product()
    ledger_states=len(proof);rows=core()
    clock['joint']=now()-start;start=now()
    if not rows and not over:
        need(p!=None,'negative base')
        if method!='connected':need(not connected(),'backend contradicted')
    clock['refutation']=now()-start;start=now()
    if rows:
        data=[];assignment={};policy={}
        for j,s in enumerate(rows):
            word=[t[i][(s>>i)&1] for i in range(len(A))];a['archive'].append(word)
            tasks=sorted(w[0] for w in word) if p!=None else []
            assignment.update(dict.fromkeys(tasks,'room'))
            policy[d['bans'][j] if p!=None else 'go']=[j,-1]
            data.append(dict(cost=str(Q(-led[j][2],g['den'])),x=str(led[j][1]),cool=[],tasks=tasks,
                             fail=[d['bans'][1-j]] if p!=None else []))
        a['plan']=dict(value=str(price),rows=data,assignment=assignment,bans=d['bans'],policy=dict(nodes=[policy],days=1))
    clock['backfill']=now()-start;start=now()
    nodes=[[k,*v] for k,v in proof.items()]
    if rows or over:nodes=nodes[:ledger_states]
    cert=dict(format='conflict-dag-1',source=digest(g),nodes=nodes)
    m.update(ledger_states=ledger_states,all_states=len(proof),cache_hits=solve.cache_info().hits,
             connected=steps[0],product=steps[1],reason='budget' if over else 'witness' if rows else 'distance')
    clock['issue']=now()-start
    solve.cache_clear()
    return a,cert

