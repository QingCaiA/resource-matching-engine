"""Forward compiler. No price-vector search. All gates indexed in canonical order."""
from collections import defaultdict
from itertools import product
from .compile_paths import routes,Problem,union,match
from .protocol import arity,token
from .uc_contract import need
from fractions import Fraction as Q

def partition(word):
    seen={}
    return tuple(seen.setdefault(x,i) for i,x in enumerate(word))

def build(d,tree,meter,menus=None):
    L,reports=menus if menus is not None else zip(*(routes(d,*pair,meter) for pair in d['demands']))
    P=Problem(d,L,tree)
    P.meter=meter
    hot=getattr(meter,'hot',None)
    if hot is not None:
        import hot6
        hot6.ledger(P,hot)
    else:P.ledger()
    meter.peak('columns',len(P.audit))
    P.h=h=arity(d,L,P.n)
    meter.peak('arity',h)
    P.letters=[sorted(M,key=token) for M in L]
    P.gates=[];P.roots={}
    P.reports=reports
    if not h:return P
    flat=(0,)*h
    for v in P.nodes:
        if hot is not None and hot6.load_gate(P,v,hot):continue
        buckets=defaultdict(list)
        want=set(v.J)|set(v.test)
        def emit(rows,E,classes,term):
            if not v.seats(E) or any(not v.must<=u for u,f,c in rows):return
            if any(len(set(classes[j]))>P.scopes[2][j][1] for j in want):return
            key=(tuple((u&v.U,f,c) for u,f,c in rows), E&v.E,tuple(classes[j] for j in v.J))
            buckets[key].append(term)
        if v.i!=None:
            i=v.i;menu=P.letters[i];alphabet=range(len(menu))
            cap=min([h]+[P.scopes[2][j][1] for j in want])
            def words(prefix,seen):
                if len(prefix)==h:
                    yield prefix
                    return
                for z in (alphabet if len(seen)<cap else seen):
                    yield from words(prefix+(z,),seen|{z})
            choices=words((),frozenset()) if cap<h else product(alphabet,repeat=h)
            for word in choices:
                meter('joins')
                K=[menu[j] for j in word]
                emit([k[:3] for k in K],union(k[3] for k in K),dict.fromkeys(want,partition(word)),
                     ('L',i,word,tuple(L[i][w][2] for w in K)))
        else:
            small,big=sorted((v.A,v.B),key=lambda c:len(c.table))
            bad=defaultdict(int)
            for j,(A,*_) in enumerate(small.table):
                for p,(U,*_) in enumerate(A):
                    for x in U:bad[p,x]|=1<<j
            full=(1<<len(small.table))-1
            for A,E,R,u in big.table:
                mask=full
                for p,(U,*_) in enumerate(A):
                    for x in U:mask&=~bad.get((p,x),0)
                while mask:
                    j=mask.bit_length()-1;mask^=1<<j
                    meter('joins')
                    B,F,S,w=small.table[j]
                    equiv={a:partition(zip(R.get(a,flat),S.get(a,flat))) for a in want}
                    rows=[tuple(x|y for x,y in zip(r,s)) for r,s in zip(A,B)]
                    emit(rows,E|F,equiv,('P',u,w) if big is v.A else ('P',w,u))
        def key(k):
            a,e,r=k
            return tuple(map(token,a)),tuple(sorted(e)),r
        v.table=[]
        for A,E,R in sorted(buckets,key=key):
            u=len(P.gates)
            v.table.append((A,E,dict(zip(v.J,R)),u))
            P.gates.append(sorted(buckets[A,E,R]))
        if hot is not None:hot6.save_gate(P,v,hot)
    P.roots={u:A for A,E,R,u in P.root.table}
    return P

def restore(P,pick,keys,x,game,U):
    k=len(keys)
    raw=[[None]*len(P.L) for _ in keys]
    tasks=[set() for _ in keys]
    def trace(p):
        if p[1][0]=='L':
            _,i,word,_=p[1]
            for j in range(k):
                w=P.letters[i][word[j]]
                raw[j][i]=list(P.L[i][w][3]);tasks[j].update(w[3])
        else:
            trace(p[2]);trace(p[3])
    trace(pick)
    val,policy=game.eval(pick[0],True)
    assignment=match(P.d,union(tasks))
    need(assignment is not None,'lost task matching')
    rows=[dict(x=str(x[j]),cost=str(Q(pick[0][j],U)),fail=sorted(f),cool=sorted(c),tasks=sorted(tasks[j]))
          for j,(_,f,c) in enumerate(keys)]
    return raw,dict(value=str(Q(val,U)),policy=policy,bans=P.d['bans'],rows=rows,assignment=assignment)
