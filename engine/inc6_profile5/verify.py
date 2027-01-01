"""Independent checks. No calls to the profile compiler, assignment algorithm or optimizer."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from fractions import Fraction as Q
from math import lcm,prod
from hashlib import sha256
from .syntax import need,blob,num,validate_input
from .wire import translate,Undecided,Limit
from .replay import inspect

def structural(d,p,layout):
    k=len(d['demands'])
    need(2<=k<=14 and len(d['bans'])==2 and not d.get('must') and type(p)==int and 0<=p<k,'shape')
    need(len(d['rule']['layers'])<=25 and len(d['arcs'])<=3000,'size')
    need(len(set(sum(d['demands'],[])))==2*k,"endpoints")
    for i in range(k):
        need(i==p or any(i in I and b==1 for I,b in d.get('limits',[])),'unfixed event')
    rows=[[a for a in d['arcs'] if [a['src'],a['dst']]==e] for e in d['demands']]
    need(sum(map(len,rows))==len(d['arcs']),'extra adjacency')
    tokens=defaultdict(list); linked=defaultdict(set); used=defaultdict(set)
    bans=d['bans']
    for i,row in enumerate(rows):
        for a in row:
            need(a.get('channel') and not a.get('cool') and (p==i or not a.get('fail')),'invalid feature')
            if p==i:
                F=a.get('fail',[])
                g=int(bans[0] in F)+2*int(bans[1] in F)
                tokens[g,str(Q(a['cost']))].append(a)
            linked[a['channel']].add(a['id'])
            for t in a.get('tasks',[]): used[t].add(a['id'])
    need(len(linked)<=30 and len(used)<=600,'size')
    if layout['mode']=='all':
        D=layout['dispatch']
        need(set(layout)=={'mode','dispatch'} and type(D)==dict and D.keys()==used.keys(),'all ids')
        need(all(P in d['eligible'][t] for t,P in D.items()) and
             all(n<=d['pools'][P] for P,n in Counter(D.values()).items()),'all-task packing')
        def feasible(m,Q): return True
    else:
        need(layout['mode']=='uniform' and set(layout)==set('types mode unit seats'.split()),'layout')
        B=layout['types']
        need(type(B)==dict and B.keys()==used.keys() and B,'tasks')
        pools=set(d['eligible'][next(iter(B))])
        need(all(set(d['eligible'][t])==pools for t in used),'eligible sets')
        cap=sum(d['pools'][x] for x in pools)
        private={s:0 for s in linked}
        fixed=0; marks=[]
        for t,tag in B.items():
            need(type(tag)==list and len(tag)==2,'task tag')
            mode,index=tag
            if mode=='person':
                need(used[t]==linked[index] and index in private,'channel emission')
                private[index]+=1
            elif mode=='offer':
                need(type(index)==list and all(type(z)==list and len(z)==2 and type(z[0])==int
                       and tuple(z) in tokens for z in index),'pilot emission')
                need(used[t]=={a['id'] for z in index for a in tokens[tuple(z)]},'pilot task')
                marks.append(set(map(tuple,index)))
            else:
                need(mode=='fixed' and type(index)==int and 0<=index<k and p!=index and rows[index] and
                     all(t in a.get('tasks',[]) for a in rows[index]),'fixed emission')
                fixed+=1
        need(type(layout['unit'])==type(layout['seats'])==int and cap==layout['seats'] and
             set(private.values())=={layout['unit']},'uniform counts')
        def feasible(m,T):
            return fixed+m*layout['unit']+sum(bool(S&T) for S in marks)<=cap
    return rows[:p]+rows[p+1:],tokens,sorted(linked),feasible

def count(rows,tokens,people,feasible):
    # Inclusion-exclusion over common events.
    r=len(rows); n=len(people); index={j:i for i,j in enumerate(people)}
    if n<=r or not tokens: return 0,[0]*4
    scale=lcm(*(Q(a['weight']).denominator for row in rows for a in row),
              *(Q(a['weight']).denominator for L in tokens.values() for a in L))
    E=[[(index[a['channel']],int(scale*Q(a['weight']))) for a in row] for row in rows]
    P=[(index[a['channel']],t[0],int(scale*Q(a['weight']))) for t,L in tokens.items() if feasible(r+1,{t}) for a in L]
    total=0; weights=[0]*4
    for mask in range(1,1<<r):
        sign=1 if (r-mask.bit_count())%2==0 else -1
        N=[0]*n; W=[0]*n
        for i,col in enumerate(E):
            if mask>>i&1:
                for j,w in col: N[j]+=1; W[j]+=w
        a=[1]+[0]*r; b=a.copy()
        for u,v in zip(N,W):
            if not u: continue
            for h in range(r,0,-1):
                a[h]+=u*a[h-1]; b[h]+=v*b[h-1]
        for j,g,w in P:
            x=y=1
            for h in range(1,r+1): x=a[h]-N[j]*x; y=b[h]-W[j]*y
            total+=sign*x; weights[g]+=sign*w*y
    return total,[Q(u,scale**(r+1)) for u in weights]

def bounds(rows,tokens,people,feasible,B):
    need(type(B)==dict and len(B)<=10000,'bound count')
    n=len(people); r=len(rows)
    m=lcm(*(Q(a['cost']).denominator for row in rows for a in row))
    C=[[min((int(m*Q(a['cost'])) for a in row if a['channel']==j),default=None)
        for j in people] for row in rows]
    R=sum(max((abs(x) for x in row if x is not None),default=0) for row in C)
    A=[[x if x is not None else 2*R+1 for x in row] for row in C]
    prices=[[None]+[c for g,c in tokens if g==i] for i in range(4)]
    if prod(map(len,prices))>10001: raise Limit('profile bound')
    available={token:{a['channel'] for a in L} for token,L in tokens.items()}
    expected=set(); results=[]
    for P in product(*prices):
        S=[i for i,c in enumerate(P) if c is not None]
        if not S: continue
        # Restricted growth strings generate each partition once.
        for code in product(*(range(i+1) for i in range(len(S)))):
            if any(code[i]>max(code[:i])+1 for i in range(1,len(S))): continue
            q=1+max(code); size=r+q
            if n<size or not feasible(size,{(i,P[i]) for i in S}): continue
            blocks=[[i for i,t in zip(S,code) if t==b] for b in range(q)]
            D=[[0 if all(j in available[i,P[i]] for i in b) else 2*R+1 for j in people] for b in blocks]
            if not all(0 in row for row in D): continue
            key=blob([P,blocks]).decode()
            need(key in B,'missing dual for one price profile / partition')
            expected.add(key)
            z=B[key]
            need(type(z)==dict and set(z)=={'left','right','perm'},'dual fields')
            u,v,pi=z['left'],z['right'],z['perm']
            for seq,k in ((u,size),(v,n),(pi,size)):
                need(type(seq)==list and len(seq)==k and all(type(x)==int for x in seq),'integer vectors')
            need(max(v)<=0 and len(set(pi))==size and min(pi)>=0 and max(pi)<n,'matching')
            total=0
            for i,row in enumerate(A+D):
                need(all(u[i]+v[j]<=x for j,x in enumerate(row)),'dual violation')
                total+=row[pi[i]]
            need(total==sum(u)+sum(v),'dual gap')
            if total<=R: results.append({i:Q(total,m)+Q(P[i]) for i in S})
    need(expected==B.keys(),'unexpected proof entries')
    return results

def columns(d,w,prices):
    ledger={}
    for f,b in zip((0,1,2),[None]+d['bans']):
        mass=sum(w[g] for g in range(4) if not g&f)
        low=min((c for g,c in prices.items() if not g&f),default=None)
        ledger[frozenset(),b]=mass,low
    return ledger

def competitor(d,c,cap,strict,budget):
    # Decision recursion on residual budgets, independent of policy encoding and minimization.
    rule=d['rule']; layers=rule['layers']
    F={g:{d['bans'][i] for i in (0,1) if g&(1<<i)} for g in c}
    @lru_cache(None)
    def can(t,balance):
        budget[0]+=1
        if budget[0]>100000: raise Undecided('independent exclusion budget')
        if t==len(layers):
            return cap is None or all((z>0 if strict else z>=0) for _,z in balance)
        L=layers[t]
        for o in {L[i]['obs'] for i,_ in balance}:
            hidden=[(L[i],z) for i,z in balance if L[i]['obs']==o]
            for g,price in c.items():
                rem={}
                for node,z in hidden:
                    if node['ban'] in F[g]: break
                    exits=[e for e in node['edges'] if not e.get('cool') and set(e.get('fail',F[g]))==F[g]]
                    if not exits: break
                    for e in exits:
                        j=e['to']; left=0 if cap is None else z-price-Q(e.get('fee',0))
                        if j not in rem or left<rem[j]: rem[j]=left
                else:
                    if can(t+1,tuple(sorted(rem.items()))): break
            else: return False
        return True
    return can(0,tuple((i,cap) for i in rule['initial']))

def check(source,a,p):
    need(type(p)==dict and set(p)==set('format source pivot deployment bounds'.split()) and
         p['format']=='pivot-profile/2' and p['source']==sha256(blob(source)).hexdigest(),'attachment')
    d=translate(source) if source.get('kind')=='pivot-v1' else source
    validate_input(d)
    rows,tokens,people,feasible=structural(d,p['pivot'],p['deployment'])
    n,m=count(rows,tokens,people,feasible)
    options=bounds(rows,tokens,people,feasible,p['bounds'])
    raw={g:min(c[g] for c in options if len(c)==1 and g in c) for g in range(4) if m[g]}
    need(set(raw)=={g for c in options if len(c)==1 for g in c},'class consistency')
    ledger=columns(d,m,raw)
    inspect(d,a,n,ledger)
    if not n: return True
    h=len(a['archive']) if a['plan'] else None
    low=-min(m[0],m[3]); high=min(m[1],m[2]); budget=[0]
    for z in {low,high,Q(low+high,2)}:
        w=[m[0]+z,m[1]-z,m[2]-z,m[3]+z]
        T={i for i,v in enumerate(w) if v}; q=len(T)
        if q>d['H'] or (h is not None and q>h): continue
        if any((q if p['pivot'] in I else 1)>b for I,b in d.get('limits',[])): continue
        cap=(num(a['plan']['value']) if q==h else (None if d.get('B') is None else Q(d['B'])))
        for c in options:
            if c.keys()!=T or columns(d,w,c)!=ledger: continue
            need(not competitor(d,c,cap,q==h,budget),'a strictly better strategy exists')
    return True

def verify(source,a,p):
    try: return check(source,a,p)
    except (ValueError,Limit,Undecided): raise
    except (KeyError,TypeError,ArithmeticError,AttributeError,IndexError) as e:
        raise ValueError('invalid proof or answer') from e
