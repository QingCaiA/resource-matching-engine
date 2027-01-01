from fractions import Fraction as Q
from functools import lru_cache
from .wire import Undecided,num
from collections import defaultdict
def strategy(d,S,charges,stats):
    # Worst accumulated price per hidden state in this public history.
    rule=d['rule']; layers=rule['layers']; h=len(layers)
    sets=[{b for j,b in enumerate(d['bans']) if g>>j&1} for g in S]
    moves={}
    @lru_cache(None)
    def value(t,history):
        stats['beliefs']+=1
        if stats['beliefs']>100000: raise Undecided('controller search budget')
        if t==h: return max(v for i,v in history)
        signals=defaultdict(list)
        for i,v in history: signals[layers[t][i]['obs']].append((i,v))
        actions={}; vals=[]
        for o,poss in signals.items():
            best=None
            for j,F in enumerate(sets):
                tail={}
                for i,v in poss:
                    state=layers[t][i]
                    if state['ban'] in F: break
                    legal=False
                    for edge in state['edges']:
                        if edge.get('cool') or ('fail' in edge and set(edge['fail'])!=F): continue
                        legal=True
                        u=edge['to']; x=v+charges[S[j]]+num(edge.get('fee',0))
                        tail[u]=max(tail.get(u,x),x)
                    if not legal: break
                else:
                    nxt=tuple(sorted(tail.items()))
                    z=value(t+1,nxt)
                    if z is not None and (best is None or z<best):
                        best=z; actions[o]=(j,nxt)
            if best is None: return
            vals.append(best)
        moves[t,history]=actions
        return max(vals)
    start=tuple(sorted((i,Q(0)) for i in rule['initial']))
    v=value(0,start)
    if v is None: return
    nodes=[]
    @lru_cache(None)
    def encode(t,x):
        if t==h: return -1
        j=len(nodes); nodes.append({})
        for o,(a,nxt) in moves[t,x].items(): nodes[j][o]=[a,encode(t+1,nxt)]
        return j
    encode(0,start)
    return v,dict(days=h,nodes=nodes)

def weights(S,w):
    T=sum(w); U=w[0]+w[2]; V=w[0]+w[1]
    base=[Q(0),V,U,U+V-T]
    excluded={base[g] for g in range(4) if g not in S}
    if len(excluded)>1: return
    x=next(iter(excluded)) if excluded else (max(Q(0),U+V-T)+min(U,V))/2
    W=[x,V-x,U-x,T-U-V+x]
    if all(W[g]>0 if g in S else W[g]==0 for g in range(4)): return W


