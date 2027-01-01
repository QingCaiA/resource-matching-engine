from .chains import *
def discover(g):
    A,p,L=parse(g);twins=defaultdict(list)
    for v,N in enumerate(A):twins[N].append(v)
    # For the automatic parser require each port to participate in the matching.
    blocks=[]
    for N,M in twins.items():
        if len(M)>=2 and len(M)+1==N.bit_count() and all(A[j].bit_count()==len(M)+1 for j in positions(N)):
            blocks.append([list(positions(N)),M])
    return sorted(blocks)
def profiles(g,B):
    r,home,E,p,L=layout(g,B);k=len(B);M=range(k)
    H={tuple(sorted((home[u],home[v]))) for u,v in E}
    best=[]
    for mask in range(1<<k):
        if best and mask.bit_count()<len(best[0]):continue
        if any(mask>>a&1 and mask>>b&1 for a,b in H):continue
        S=set(positions(mask))
        if not best or len(S)>len(best[0]):best=[]
        best.append(S)
    for S in best:
        for i in M:
            if i in S:continue
            blocked={v for a,b in E for v,u in [(a,b),(b,a)] if home[v]==i and home[u] in S}
            require(len(blocked)>=2,'a noncanonical optimum may exist')
    alpha=k*(r-1)+len(best[0])
    def expand(S):return set().union(*(set(B[i][int(i not in S)]) for i in M))
    off=[S for S in best if p not in expand(S)];on=[S for S in best if p in expand(S)]
    require(off and on,'both regimes must attain alpha')
    lock={home[v] for v in L}
    valid=[(len(X^Y),i,j) for i,X in enumerate(off) for j,Y in enumerate(on) if not lock&(X^Y)]
    if not valid:return best,alpha,None,[]
    d,i,j=min(valid)
    return best,alpha,(2*r-1)*d,[expand(off[i]),expand(on[j])]
def counts(g,B):
    r,home,E,p,L=layout(g,B);k=len(B);total=active=0
    for mask in range(1<<k):
        # Set of blocks taking no inner vertex. Every other block takes a nonempty inner set.
        A=set(positions(mask))
        F=[(x,y) for x,y in E if {home[x],home[y]}<=A]
        count=3**len(F)*2**(r*len(A)-2*len(F))*(2**(r-1)-1)**(k-len(A))
        total+=count
        if p in B[home[p]][0]:
            if home[p] in A:active+=count//(3 if any(p in e for e in F) else 2)
        elif home[p] not in A:active+=count//(2**(r-1)-1)*2**(r-2)
    return [total-active,active]
