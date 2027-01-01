"""Memory syntax and executable sparse tables. No game logic."""
from .hz_common import *
from math import prod
from dataclasses import dataclass

@dataclass(frozen=True)
class Port:
    sizes:tuple
    read:tuple
    write:tuple
    @property
    def K(self): return prod(self.sizes)
    @property
    def clones(self): return any(w and w[2] for w in self.write)
    @property
    def free(self):
        return len(self.sizes)==1 and self.read==(0,) and self.write==(((0,),True,False),)
    @property
    def zero(self): return (0,)*len(self.sizes)
    def action(self,m,o): return (o,)+tuple(m[i] for i in self.read)
    def key(self,i,m,o,j):
        r,signal,row=self.write[i]
        return (o if signal else '', j if row else -1)+tuple(m[k] for k in r)
    def wire(self):
        return dict(sizes=list(self.sizes),read=list(self.read),write=[
            dict(read=list(w[0]),obs=w[1],row=w[2]) if w else 'hold' for w in self.write])
    def info(self):
        return dict(symbols=self.K,packed_bits=(self.K-1).bit_length(),
                    register_bits=sum((v-1).bit_length() for v in self.sizes),
                    read_symbols=prod(self.sizes[i] for i in self.read),
                    written_bits=sum((v-1).bit_length() for v,w in zip(self.sizes,self.write) if w))
def parse(m):
    if m is None: return
    if type(m) is int: m=dict(sizes=[m])
    fields(m,'sizes','read write')
    S=m['sizes']
    need(type(S) is list and S and all(nat(x)>0 for x in S),'memory sizes')
    allidx=list(range(len(S)))
    def scope(z):
        need(type(z) is list and all(nat(i)<len(S) for i in z) and len(set(z))==len(z),'read scope')
        return tuple(z)
    W=m.get('write',[{} for _ in S])
    need(type(W) is list and len(W)==len(S),'writers')
    def writer(w):
        if w=='hold': return None
        fields(w,'','read obs row')
        o,j=w.get("obs",True),w.get("row",False)
        need(type(o) is type(j) is bool,'visibility')
        return scope(w.get('read',allidx)),o,j
    return Port(tuple(S),scope(m.get('read',allidx)),tuple(map(writer,W)))

def pack(P,As,Ws):
    def items(d): return [[list(k),v] for k,v in sorted(d.items())]
    return dict(format='LOCAL/1',port=P.wire(),days=len(As),
                program=[dict(act=items(A),put=[items(w) for w in W]) for A,W in zip(As,Ws)])

def unpack(P,pol,h,layers):
    fields(pol,'format port days program')
    need(pol['format']=='LOCAL/1' and blob(pol['port'])==blob(P.wire()) and
         nat(pol['days'])==len(layers) and type(pol['program']) is list and
         len(pol['program'])==len(layers),'policy and permissions')
    A=[]; W=[]
    for z,L in zip(pol['program'],layers):
        fields(z,"act put")
        obs={q['obs'] for q in L}
        def table(xs,i=None):
            need(type(xs) is list,'program list')
            m={}
            for item in xs:
                need(type(item) is list and len(item)==2 and type(item[0]) is list,'instruction')
                k,v=item
                if i is None:
                    need(k and k[0] in obs and nat(v)<h,'action')
                    r=P.read; a=k[1:]
                else:
                    w=P.write[i]
                    need(w and len(k)>=2 and (k[0] in obs if w[1] else k[0]=='') and
                         (nat(k[1])<h if w[2] else type(k[1]) is int and k[1]==-1) and nat(v)<P.sizes[i],'write')
                    r=w[0]; a=k[2:]
                need(len(r)==len(a) and all(nat(x)<P.sizes[b] for x,b in zip(a,r)) and tuple(k) not in m,'memory cell')
                m[tuple(k)]=v
            return m
        A.append(table(z['act']))
        need(type(z['put']) is list and len(z['put'])==len(P.sizes),'write width')
        W.append([table(u,i) for i,u in enumerate(z['put'])])
    return A,W

def step(plan,memory,obs):
    pol=plan['policy']
    if 'nodes' in pol:
        need(nat(memory)<len(pol['nodes']),'pointer')
        return tuple(pol['nodes'][memory][obs])
    P=parse(pol['port'])
    t,v=divmod(nat(memory),P.K)
    need(t<pol['days'] and type(obs) is str,'public input')
    z=pol['program'][t]; m=[]
    for size in P.sizes: v,x=divmod(v,size); m.append(x)
    def find(a,k):
        for u,b in a:
            if tuple(u)==k: return b
        raise ValueError('unreachable instruction')
    j=find(z['act'],P.action(m,obs))
    nxt=0
    for i in reversed(range(len(P.sizes))):
        x=m[i] if P.write[i] is None else find(z['put'][i],P.key(i,m,obs,j))
        nxt=nxt*P.sizes[i]+x
    return j,((t+1)%pol['days'])*P.K+nxt
