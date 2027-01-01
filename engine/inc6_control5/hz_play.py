"""Belief graph, block thresholds and resource-bounded policy enumeration."""
from .hz_common import *

def optimize(rule,rows,mode,mem,mon):
    L,compatible,C=compile_game(rule,rows)
    if mem is not None: return limited(rule,L,compatible,C,mode,mem,mon)
    initial=(0,-1,tuple(sorted((i,Q(0)) for i in rule["initial"])))
    queue=[initial]; found={initial}; graph={}; T=len(L); layers=[[] for _ in L]
    for k in queue:
        mon.pay(1,'belief')
        t,last,vec=k
        layers[t].append(k)
        blocks=defaultdict(list)
        for i,w in vec: blocks[L[t][i][0]].append((i,w))
        choices=graph[k]={}
        for obs,B in sorted(blocks.items()):
            choices[obs]=[]
            for j,c in enumerate(C):
                if not compatible[last][j]: continue
                out={}
                for i,w in B:
                    edges=L[t][i][1][j]
                    if not edges: break
                    for u,fee in edges:
                        mon.pay()
                        out[u]=max(out.get(u,w+fee),w+fee)
                else:
                    z=max(out.values())
                    if t+1<T: dest=(t+1,j,tuple(sorted((u,v-z) for u,v in out.items())))
                    elif mode=='repeat': dest=(0,j,tuple((u,Q(0)) for u in sorted(out)))
                    else: dest=None
                    if dest is not None and dest not in found:
                        queue.append(dest); found.add(dest)
                    choices[obs].append((c+z,j,dest))
    live=set(layers[0]); opt=None; policy=None
    stats=dict(vertices=len(graph),starts=len(live),width=max(map(len,layers)),rounds=0)
    while initial in live:
        stats['rounds']+=1
        values={}; policy0={}
        for t in reversed(range(T)):
            for k in layers[t]:
                dec={}; worst=None
                for obs,acts in graph[k].items():
                    best=None
                    for cost,j,dest in acts:
                        mon.pay()
                        if t==T-1:
                            if dest is not None and dest not in live: continue
                        elif dest in values: cost+=values[dest]
                        else: continue
                        if best is None or cost<best:
                            best=cost; dec[obs]=(j,dest)
                    if best is None: break
                    worst=best if worst is None else max(worst,best)
                else:
                    values[k]=worst; policy0[k]=dec
        if not live<=values.keys(): live.intersection_update(values); continue
        z=max(values[k] for k in live)
        if opt is None or z<opt: opt=z; policy=policy0
        live={k for k in live if values[k]<z}
    if policy is None: return None,None,stats
    nodes=[]; order=[initial]; ids={initial:0,None:-1}
    for k in order:
        node={}
        for obs,(j,dest) in policy[k].items():
            if dest not in ids: ids[dest]=len(order); order.append(dest)
            node[obs]=[j,ids[dest]]
        nodes.append(node)
    return opt,dict(days=T,nodes=nodes),stats

def limited(rule,L,compat,C,mode,K,mon):
    # Complete a partial deterministic transducer only when an observable key is reached.
    # A block entry contains an actual state, previous row, and memory slot.
    T=len(L); best=None; answer=None; D={}; stats=dict(branches=0,complete=0)
    def evaluate():
        seen=set(); Q0=[(s,-1,0) for s in rule['initial']]
        peak=None
        for start in Q0:
            if start in seen: continue
            seen.add(start); live={start:Q(0)}
            for t,level in enumerate(L):
                nxt={}
                for (s,last,m),v in live.items():
                    mon.pay()
                    o,actions=level[s]; key=t,m,o
                    if key not in D: return key,None
                    j,u=D[key]
                    if not compat[last][j] or not actions[j]: return None,None
                    for r,f in actions[j]:
                        p=(r,j,u); b=v+f+C[j]
                        nxt[p]=max(nxt.get(p,b),b)
                live=nxt
            if mode=="repeat": Q0.extend(live)
            val=max(live.values())
            peak=val if peak is None else max(peak,val)
        return None,peak
    def visit():
        nonlocal best,answer
        mon.pay(1,'belief'); stats['branches']+=1
        key,val=evaluate()
        if key is None:
            if val is not None:
                stats['complete']+=1
                if best is None or val<best: best=val; answer=D.copy()
            return
        for j in range(len(C)):
            for u in ([-1] if mode=='finite' and key[0]==T-1 else range(K)):
                D[key]=j,u; visit()
        del D[key]
    visit()
    if answer is None: return None,None,stats
    mon.pay(T*K)
    nodes=[{} for _ in range(T*K)]
    for (t,m,o),(j,u) in answer.items():
        nodes[t*K+m][o]=[j,-1 if u==-1 else ((t+1)%T)*K+u]
    return best,dict(days=T,nodes=nodes),stats
