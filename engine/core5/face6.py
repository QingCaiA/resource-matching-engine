"""Split ties on a minimum-sum face using leaf-local linear objectives."""
from .modular import forced
from .prices import sums
def balance(G,game,valid,cap,best):
    D=forced(game,0)
    if len(D)!=2:return best
    j,k=sorted(D)
    terms=sum(map(len,G.edges.values()))
    # Two traversals on the same slice. Do not spend more than 1/8 of
    # the original forward price trial budget on this optional probe.
    if 2*terms+G.m.c['face_terms']>G.m.limits['trials']//8 or 2*terms>G.m.limits['trials']-G.m.c['trials']:
        return best
    spread={}
    for i in G.seq:
        for e in G.edges[i]:
            if e[0]=='L':
                spread.setdefault(e[1],set()).add((e[3][j],e[3][k]))
    order=sorted(v for v,r in spread.items() if len(r)>1)
    if len(order)<2:return best
    left=set(order[:len(order)//2])
    for a,b in ((j,k),(k,j)):
        records={}
        for i in G.seq:
            win=None
            for t in G.edges[i]:
                G.m('trials');G.m('face_terms')
                if t[0]=='L':
                    c=t[3];score=c[j]+c[k],c[a if t[1] in left else b]
                    ptr=(c,t)
                else:
                    u,x=records[t[1]];v,y=records[t[2]]
                    score=sums(u,v);ptr=(sums(x[0],y[0]),t,x,y)
                if win is None or score<win[0]:win=score,ptr
            records[i]=win
        cost,p=records[G.root]
        if valid(p[0]):
            v=game.eval(p[0])
            if (cap is None or v<=cap) and (not best or v<best[0]):
                best=v,p
                G.m('face_improved')
                if 2*v<=cost[0]-D[j]-D[k]+1:break
    return best
