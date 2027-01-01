from .chains import *
def recount(g,B):
    # IE over bad blocks taking at least one inner AND at least one outer.
    # Instead, expand each block indicator [all inner zero]+[all ports zero]-[all zero].
    r,home,E,p,L=layout(g,B);k=len(B);total=used=0
    # Sum over zero-port blocks; collapse their inner terms (2^(r-1)-1).
    # Independent second formula: fix all inner-zero blocks, then
    # require a non-empty port set there, all other ports empty. IE on the active set.
    if k>12:raise Limit('checker IE up to 12')
    cache={}
    for bits in range(1<<k):
        allowed={i for j,(O,I) in enumerate(B) if bits>>j&1 for i in O}
        val=on=1
        for x,y in E:
            if x in allowed and y in allowed:
                val*=3;on*=1 if p in (x,y) else 3
                allowed.remove(x);allowed.remove(y)
        for v in allowed:
            val*=2;on*=1 if v==p else 2
        cache[bits]=(val,on if p in B[home[p]][0] and bits>>home[p]&1 else 0)
    for X in range(1<<k):
        # X exactly the blocks using at least one port
        A=C=0;Y=X
        while True:
            s=(-1)**((X^Y).bit_count());a,c=cache[Y];A+=s*a;C+=s*c
            if not Y:break
            Y=(Y-1)&X
        m=2**((r-1)*(k-X.bit_count()));total+=A*m
        if p in B[home[p]][1]:
            if not (X>>home[p]&1):used+=A*(m//2)
        else:used+=C*m
    return [total-used,used]
def verify_all(g,a,cert):
    need(cert['source']==digest(g),'source')
    B=cert['blocks'];r,home,E,p,L=layout(g,B);k=len(B)
    # Independent checker uses combinations by decreasing size, not a stored list of cut states.
    optimum=[]
    for size in reversed(range(k+1)):
        for S in combinations(range(k),size):
            if all(home[x] not in S or home[y] not in S for x,y in E):optimum.append(list(S))
        if optimum:break
    need(blob(dict(format='block-1',source=digest(g),blocks=B,maximum=sorted(optimum),distance=cert['distance']))==blob(cert),'maximum list')
    mates=dict(E);mates.update({y:x for x,y in E})
    real=[]
    for S in optimum:
        row=set()
        for j,(O,I) in enumerate(B):
            if j not in S:need(sum(v in mates and home[mates[v]] in S for v in O)>=2,'ties')
            row.update(O if j in S else I)
        real.append(row)
    first=[x for x in real if p not in x];second=[x for x in real if p in x];need(first and second,'pivot')
    D=min((len(x^y) for x in first for y in second if not (x^y)&L),default=None)
    need(blob(D)==blob(cert['distance']),'distance')
    c=recount(g,B);alpha=len(real[0]);pair=[]
    if a['plan']!=None:
        _,t=convert(g);pair=[{g['ids'].index(v) for v in row} for row in restore(g,t,a)]
        need(len(pair)==2 and pair[0] in first and pair[1] in second and not (pair[0]^pair[1])&L and len(pair[0]^pair[1])==D,'witness')
    elif D!=None and D<=g['spare']:need(g['B']!=None and Q(g['B'])<-alpha,'false negative')
    need(blob(a)==blob(answer(g,B,c,alpha,D,pair)),'payload')
    return True
