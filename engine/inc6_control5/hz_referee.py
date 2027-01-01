"""Adversarial tests. Capped writes by explicit Mealy tables. Unrestricted by signal blocks."""
from .hz_common import *
from itertools import product

def moves(s,row):
    f,k,x,c=row
    if s["ban"] in f: return []
    return [(e["to"],c+num(e.get("fee",0))) for e in s["edges"]
            if f==frozenset(e.get("fail",f)) and k==frozenset(e.get("cool",k))]

def replay(rule,rows,policy,mode,K,mon,checking=True):
    fields(policy,'nodes days')
    L=rule['layers']; T=len(L); nodes=policy['nodes']
    need(type(nodes) is list and len(nodes)>0 and nat(policy['days'])==T and all(type(n) is dict for n in nodes),'policy')
    if K is not None: need(len(nodes)==T*K,'write space')
    marked=set(); used=[set() for n in nodes]; phase={}
    pending=[(s,0,Z) for s in rule['initial']]; peak=None
    for start in pending:
        if start in marked: continue
        marked.add(start)
        scores={start:Q(0)}
        for t,layer in enumerate(L):
            out={}
            for (s,m,k),u in scores.items():
                mon.pay()
                need(phase.setdefault(m,t)==t and (K is None or m//K==t),'phase alias')
                z=layer[s]; o=z['obs']; used[m].add(o)
                q=nodes[m].get(o)
                need(type(q) is list and len(q)==2 and all(type(i) is int for i in q),'uncovered public signal')
                j,n=q
                end=mode=='finite' and t==T-1
                need(0<=j<len(rows) and (n==-1 if end else 0<=n<len(nodes)),'invalid action or pointer')
                actions=moves(z,rows[j])
                need(actions and k.isdisjoint(rows[j][1]),'blocked control')
                for dest,c in actions:
                    x=(dest,n,rows[j][1]); out[x]=max(out.get(x,u+c),u+c)
            scores=out
        if mode=='repeat': pending.extend(scores)
        val=max(scores.values()); peak=val if peak is None else max(peak,val)
    if checking:
        need(all(u==v.keys() for u,v in zip(used,nodes)),'spurious signal')
        if K is None: need(len(phase)==len(nodes),'spurious pointer')
    return peak

def challenge(rule,rows,mode,K,cap,strict,mon):
    def ok(v): return cap is None or (v<cap if strict else v<=cap)
    L=rule['layers']; T=len(L)
    if K is not None:
        positions=[]; domain=[]; num_tables=1
        for t,layer in enumerate(L):
            last=mode=='finite' and t==T-1
            for m in range(K):
                for o in sorted({s['obs'] for s in layer}):
                    num_tables*=len(rows)*(1 if last else K)
                    mon.cap('belief',num_tables)
                    positions.append((t*K+m,o))
                    domain.append([[j,n] for j in range(len(rows)) for n in
                                   ([-1] if last else range(((t+1)%T)*K,((t+1)%T+1)*K))])
        for program in product(*domain):
            mon.pay(1,'belief')
            nodes=[{} for _ in range(T*K)]
            for (m,o),pair in zip(positions,program): nodes[m][o]=pair
            try: v=replay(rule,rows,dict(nodes=nodes,days=T),mode,K,mon,False)
            except ValueError: continue
            if ok(v): return True
        return False

    # Discover post-observation vertices, normalizing against the smallest offset.
    work=[]; blocks={}; vertices=[[] for _ in L]
    def split(t,y,cost):
        parts=defaultdict(dict)
        for s,w in cost.items(): parts[L[t][s]['obs']][s]=w
        answer=[]
        for g in parts.values():
            offset=min(g.values())
            key=t,y,frozenset((s,w-offset) for s,w in g.items())
            if key not in blocks:
                blocks[key]=[]; vertices[t].append(key); work.append(key)
            answer.append((offset,key))
        return answer
    start=split(0,Z,{s:Q(0) for s in rule['initial']})
    for k in work:
        mon.pay(1,'belief')
        t,old,post=k
        for row in rows:
            if old&row[1]: continue
            out={}
            for s,w in post:
                actions=moves(L[t][s],row)
                if not actions: break
                for i,c in actions:
                    mon.pay()
                    out[i]=max(out.get(i,c+w),c+w)
            else:
                if t+1<T: blocks[k].append((None,split(t+1,row[1],out)))
                else:
                    # The last block was normalized. Apply the threshold after returning to phase zero.
                    following=split(0,row[1],dict.fromkeys(out,Q(0))) if mode=='repeat' else []
                    blocks[k].append((max(out.values()),following))
    winning=set(vertices[0])
    while all(k in winning for _,k in start):
        price={}
        for group in reversed(vertices):
            for k in group:
                for x,nexts in blocks[k]:
                    mon.pay()
                    if x is None:
                        if not all(v in price for _,v in nexts): continue
                        x=max(c+price[v] for c,v in nexts)
                    elif not all(v in winning for _,v in nexts): continue
                    if k not in price or price[k]>x: price[k]=x
        keep={v for v in winning if v in price and ok(price[v])}
        if keep==winning: return True
        winning=keep
    return False
