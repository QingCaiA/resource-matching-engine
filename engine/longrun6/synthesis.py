"""Local read/write synthesis. No verifier calls."""
from .access import *
from itertools import product
from time import perf_counter_ns as clock

INF=float("inf")

class Game:
    def __init__(self,rule,rows,P,mode,mon):
        self.L,self.ok,self.cost=compile_game(rule,rows)
        self.init=rule['initial']; self.T=len(self.L); self.h=len(rows)
        self.P=P; self.mode=mode; self.mon=mon
        self.times=defaultdict(int); self.stats=defaultdict(int)
    def heads(self,t,states,final=False):
        P=self.P
        choices={}; obs={}
        for x in states:
            q,r,m=x
            o,edges=self.L[t][q]; key=P.action(m,o)
            choices.setdefault(key,set(range(self.h))).intersection_update(
                j for j in range(self.h) if self.ok[r][j] and edges[j])
            if not choices[key]: return
            obs[m,o]=key
        for acts in product(*(sorted(l) for l in choices.values())):
            self.mon.pay()
            A=dict(zip(choices,acts))
            cells={}
            for (m,o),a in obs.items():
                for i,w in enumerate(P.write):
                    if w: cells[i,P.key(i,m,o,A[a])]=range(1 if final else P.sizes[i])
            for values in product(*cells.values()):
                self.mon.pay(len(states))
                W=[{} for _ in P.sizes]
                for (i,k),b in zip(cells,values): W[i][k]=b
                yield A,W
    def advance(self,t,x,A,W,ask=False):
        q,r,m=x; o,edges=self.L[t][q]; P=self.P
        key=P.action(m,o)
        if key not in A: return (None,key,self.h) if ask else None
        j=A[key]
        if not self.ok[r][j] or not edges[j]: return None
        u=[]
        for i,w in enumerate(P.write):
            if not w: u.append(m[i]); continue
            b=P.key(i,m,o,j)
            if b not in W[i]: return (i,b,P.sizes[i]) if ask else None
            u.append(W[i][b])
        return [( (z,j,tuple(u)),self.cost[j]+a ) for z,a in edges[j]]
    def first(self):
        # Only the first complete period; last available writers reset to 0.
        F=[({(q,-1,self.P.zero):Q(0) for q in self.init},None)]
        for t in range(self.T):
            G={}
            for D,tail in F:
                for A,W in self.heads(t,D,t+1==self.T):
                    B={}
                    for x,a in D.items():
                        for y,u in self.advance(t,x,A,W):
                            v=a+u
                            if y not in B or v>B[y]: B[y]=v
                    # Exact support dominance. No ability to observe hidden balances.
                    key=tuple(sorted(B))
                    if t==self.T-1:
                        key=(); B={None:max(B.values())}
                    front=G.setdefault(key,[])
                    self.mon.pay(len(front))
                    if any(all(R[x]<=b for x,b in B.items()) for R,_ in front): continue
                    front[:]=[(R,p) for R,p in front if not all(R[x]>=b for x,b in B.items())]
                    front.append((B,(A,W,tail)))
            F=[x for group in G.values() for x in group]
            self.mon.pay(len(F),'belief')
            self.stats['max_forward']=max(self.stats['max_forward'],len(F))
            if not F: return None,None,None
        D,p=F[0]; A=[]; W=[]
        while p:
            a,w,p=p
            A.append(a); W.append(w)
        return D[None],A[::-1],W[::-1]
    def forced(self):
        if self.T!=1 or not self.P.free or len(set(q[0] for q in self.L[0]))>1: return
        o=self.L[0][0][0]; S=frozenset(self.init); r=-1; seen={}; word=[]
        while (S,r) not in seen:
            self.mon.pay(1,'belief')
            seen[S,r]=len(word)
            legal=[j for j in range(self.h) if self.ok[r][j] and all(self.L[0][q][1][j] for q in S)]
            if not legal: return (None,None)
            if len(legal)>1: return
            r=legal[0]; word.append(r)
            S=frozenset(z for q in S for z,_ in self.L[0][q][1][r])
        u=seen[S,r]; n=len(word)
        period=next(i for i in range(1,n-u+1) if (n-u)%i==0 and all(word[t]==word[t-i] for t in range(u+i,n)))
        while u and word[u-1]==word[u+period-1]: u-=1
        self.stats['forced_symbols']=u+period
        if u+period>self.P.K: return (None,None)
        A=[{(o,t):word[t] for t in range(u+period)}]
        W=[[{(o,-1,t):t+1 if t+1<u+period else u for t in range(u+period)}]]
        return self.walk(A,W),pack(self.P,A,W)
    def walk(self,A,W,branch=False):
        init=[(0,(q,-1,self.P.zero)) for q in self.init]
        graph={}; queue=list(init); seen=set(init)
        for t,x in queue:
            self.mon.pay()
            moves=self.advance(t,x,A[t],W[t],branch)
            if moves is None: return
            if type(moves) is tuple: return (t,*moves)
            graph[t,x]=e=[(((t+1)%self.T,y),w) for y,w in moves]
            if self.mode=='finite' and t+1==self.T: continue
            for z,_ in e:
                if z not in seen: queue.append(z); seen.add(z)
        self.stats['trials']+=1
        if self.mode in ('finite','period'):
            # Start a fresh bill at every reachable boundary.
            D={x:Q(0) for x in queue if x[0]==0}
            for _ in range(self.T):
                B={}
                for x,b in D.items():
                    self.mon.pay(len(graph[x]))
                    for y,w in graph[x]:
                        if y not in B or b+w>B[y]: B[y]=b+w
                D=B
            return max(D.values())
        if self.mode=='total':
            D={x:Q(0) for x in init}
            for _ in queue:
                B=D.copy()
                for x,b in D.items():
                    self.mon.pay(len(graph[x]))
                    for y,w in graph[x]:
                        if y not in B or b+w>B[y]: B[y]=b+w
                if D==B: return max(B.values())
                D=B
            return INF
        best=None
        for start in queue:
            D={start:Q(0)}
            for k in range(1,len(queue)+1):
                B={}
                for x,b in D.items():
                    self.mon.pay(len(graph[x]))
                    for y,w in graph[x]:
                        if y not in B or b+w>B[y]: B[y]=b+w
                if start in B and (best is None or B[start]>k*best): best=B[start]/k
                D=B
        return best
    def exhaustive(self):
        A=[{} for _ in self.L]; W=[[{} for _ in self.P.sizes] for _ in self.L]
        if self.mon.hidden:
            A=[A[0]]*self.T; W=[W[0]]*self.T
        best=None; policy=None
        def dfs():
            nonlocal best,policy
            out=self.walk(A,W,True)
            if out is None: return
            if type(out) is tuple:
                t,i,k,n=out
                dest=A[t] if i is None else W[t][i]
                for v in range(n):
                    dest[k]=v
                    dfs()
                del dest[k]
            elif best is None or out<best:
                best=out; policy=pack(self.P,A,W)
        dfs()
        return best,policy
    def solve(self):
        def timed(k,f):
            t=clock(); v=f(); self.times[k]+=clock()-t
            return v
        if self.mon.hidden:
            v,pol=timed('hidden_search',self.exhaustive)
            if pol: pol['program']=pol['program'][:1]; pol['days']=1
            return v,pol
        if self.mode!='finite':
            v=timed('forced_probe',self.forced)
            if v is not None: return v
        if self.mode in ('finite','period'):
            v,A,W=timed('first_period',self.first)
            if v is None: return None,None
            if self.mode=='finite' or timed('period_probe',lambda:self.walk(A,W))==v:
                return v,pack(self.P,A,W)
        return timed('complete_search',self.exhaustive)
