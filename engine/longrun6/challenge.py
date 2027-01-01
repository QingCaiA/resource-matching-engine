"""Independent adversarial review. Does not import synthesis or forward compilation."""
from .access import *
from .hz_referee import moves
from itertools import product

INF=float("inf")
def fits(v,b,strict):
    return b is None or (v<b if strict else v<=b)

class Review:
    def __init__(self,rule,rows,P,mode,mon):
        self.L=rule["layers"]; self.P=P; self.mode=mode; self.mon=mon
        self.h=len(rows); self.rows=rows
        self.start=[(0,i,-1,P.zero) for i in rule['initial']]
        self.acts=[[[moves(q,r) for r in rows] for q in layer] for layer in self.L]
    def trans(self,t,q,r,j):
        if r!=-1 and self.rows[r][1]&self.rows[j][1]: return []
        return self.acts[t][q][j]
    def graph(self,A,W,partial=False):
        stack=list(self.start); G={}; P=self.P
        while stack:
            x=stack.pop()
            if x in G: continue
            self.mon.pay()
            t,q,r,m=x; o=self.L[t][q]['obs']
            key=(o,)+tuple(m[i] for i in P.read)
            if key not in A[t]:
                if partial: return (A[t],key,self.h)
                raise ValueError('missing act')
            j=A[t][key]; e=self.trans(t,q,r,j)
            if not e: return None
            u=list(m)
            for i,w in enumerate(P.write):
                if not w: continue
                key=(o if w[1] else '',j if w[2] else -1)+tuple(m[idx] for idx in w[0])
                if key not in W[t][i]:
                    if partial: return (W[t][i],key,P.sizes[i])
                    raise ValueError('missing write')
                u[i]=W[t][i][key]
            G[x]=[(((t+1)%len(self.L),z,j,tuple(u)),v) for z,v in e]
            if self.mode!='finite' or t+1<len(self.L): stack.extend(y for y,v in G[x])
        return G
    def test(self,G,b,strict):
        if not G: return False
        if b is None: return True
        if self.mode in ('period','finite'):
            D={}
            buckets=[[] for _ in self.L]
            for x in G: buckets[x[0]].append(x)
            for layer in reversed(buckets):
                D={x:max(c+D.get(y,Q(0)) for y,c in G[x]) for x in layer}
            return fits(max(D.values()),b,strict)
        if self.mode=='mean':
            if b==INF: return True
            D=dict.fromkeys(G,(Q(0),0))
            for _ in G:
                changed=False
                for x,e in G.items():
                    self.mon.pay(len(e))
                    u,k=D[x]
                    for y,c in e:
                        v=(u+c-b,k+int(strict))
                        if v>D[y]: D[y]=v; changed=True
                if not changed: return True
            return False
        if b==INF and not strict: return True
        V=dict.fromkeys(G,Q(0))
        for _ in range(len(G)):
            N={}
            for x,e in G.items():
                self.mon.pay(len(e))
                N[x]=max(c+V[y] for y,c in e)
            if N==V: return fits(max(N[x] for x in self.start),b,strict)
            V=N
        return False
    def actual(self,pol,v):
        layers=[sum(self.L,[])] if self.mon.hidden else self.L
        A,W=unpack(self.P,pol,self.h,layers)
        if self.mon.hidden: A=A*len(self.L);W=W*len(self.L)
        G=self.graph(A,W)
        need(G and self.test(G,v,False) and not self.test(G,v,True),'unsafe or false charge')
        return len(G)
    def first_possible(self,b,strict):
        P=self.P; current={frozenset((x,Q(0)) for x in self.start)}
        for t,L in enumerate(self.L):
            nxt=set(); last=t+1==len(self.L)
            for state in current:
                D=list(state)
                A={}; W=[{} for _ in P.sizes]
                def traverse(k,B):
                    if k==len(D):
                        if last: return fits(max(B.values()),b,strict)
                        nxt.add(frozenset(B.items()))
                        self.mon.cap('belief',len(nxt))
                        return False
                    x,c=D[k]; _,q,r,m=x; o=L[q]['obs']; key=P.action(m,o)
                    for j in ((A[key],) if key in A else range(self.h)):
                        self.mon.pay()
                        E=self.trans(t,q,r,j)
                        if not E: continue
                        fresh=key not in A; A[key]=j
                        missing=[(i,P.key(i,m,o,j)) for i,w in enumerate(P.write) if w and P.key(i,m,o,j) not in W[i]]
                        for vs in product(*(range(1 if last else P.sizes[i]) for i,k0 in missing)):
                            self.mon.pay()
                            for (i,k0),v in zip(missing,vs): W[i][k0]=v
                            u=tuple(W[i][P.key(i,m,o,j)] if w else m[i] for i,w in enumerate(P.write))
                            H=B.copy()
                            for z,fee in E:
                                y=(t+1,z,j,u)
                                H[y]=max(H.get(y,c+fee),c+fee)
                            if traverse(k+1,H): return True
                            for i,k0 in missing: del W[i][k0]
                        if fresh: del A[key]
                    return False
                if traverse(0,{}): return True
            groups=defaultdict(list)
            for s in nxt:
                costs=dict(s); k=frozenset(costs); f=groups[k]
                self.mon.pay(len(f))
                if any(all(m[x]<=costs[x] for x in k) for m in f): continue
                groups[k]=[m for m in f if any(m[x]<costs[x] for x in k)]+[costs]
            current=[tuple(c.items()) for g in groups.values() for c in g]
        return False

    def single(self,b,strict):
        if len(self.L)!=1 or not self.P.free or len({x['obs'] for x in self.L[0]})!=1: return
        S=frozenset(x[1] for x in self.start); prev=-1; trace={}; word=[]
        while (S,prev) not in trace:
            self.mon.pay(1,'belief')
            trace[S,prev]=len(word)
            forced=set.intersection(*[{j for j in range(self.h) if self.trans(0,q,prev,j)} for q in S])
            if not forced: return False
            if len(forced)!=1: return
            j=forced.pop(); word.append(j)
            S=frozenset(y for q in S for y,v in self.trans(0,q,prev,j)); prev=j
        successor=list(range(1,len(word)))+[trace[S,prev]]
        color=word[:]
        while True:
            self.mon.pay(len(word))
            seen={}; new=[]
            for i,j in enumerate(word):
                sig=(j,color[successor[i]])
                new.append(seen.setdefault(sig,len(seen)))
            if len(seen)>self.P.K: return False
            if new==color: break
            color=new
        o=self.L[0][0]['obs']
        A={(o,x):j for x,j in zip(color,word)}
        W={(o,-1,x):color[y] for x,y in zip(color,successor)}
        return self.test(self.graph([A],[[W]]),b,strict)
    def beats(self,b,strict):
        if not self.mon.hidden and self.mode!='finite':
            z=self.single(b,strict)
            if z is not None: return z
        if not self.mon.hidden and self.mode in ('finite','period'):
            ok=self.first_possible(b,strict)
            if not ok or self.mode=='finite': return ok
        A=[{} for _ in self.L]; W=[[{} for _ in self.P.sizes] for _ in self.L]
        if self.mon.hidden: A=[A[0]]*len(self.L); W=[W[0]]*len(self.L)
        def visit():
            g=self.graph(A,W,True)
            if type(g) is tuple:
                tab,key,n=g
                for v in reversed(range(n)):
                    tab[key]=v
                    if visit(): return True
                del tab[key]
                return False
            return self.test(g,b,strict)
        return visit()
