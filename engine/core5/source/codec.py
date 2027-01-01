"""Invertible archive mapping. Also re-evaluates source objects without diagram labels."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from .schema import parse,names,need,num,blob
from .check import verify_front

def raw_leaf(k,b,ids):
    named=names(ids)
    resources=[]; effects=[set(),set(),set()]
    w=Q(1); cost=Q(0)
    def include(data):
        for S,t in zip(effects,("fail","cool","tasks")): S.update(data.get(t,[]))
        resources.extend(data.get("use",[]))
    if k=="options":
        choices=[(i,z) for i,z in enumerate(b["options"]) if z["ids"]==ids]
        need(len(choices)==1,"unknown option")
        j,z=choices[0];include(z);selected={j}
        w=num(z["weight"]);cost=num(z["cost"])
    elif k=="paths":
        lookup={z["id"]:(j,z) for j,z in enumerate(b["arcs"])}
        curr,t=b["demand"];seen={curr}; selected=set()
        for label in ids:
            need(label in lookup,"arc id")
            j,z=lookup[label];selected.add(j)
            need(z["src"]==curr and z["dst"] not in seen,"non-simple or unordered")
            curr=z["dst"];seen.add(curr)
            if z.get("channel") is not None: resources.append(z["channel"])
            include(z); w*=num(z["weight"]); cost+=num(z["cost"])
        need(curr==t,"path terminus")
    else:
        edge=b.get("offers",b.get("edges"))
        V=set(); order=[];selected=set()
        for j,(label,x,y,c,m) in enumerate(edge):
            if label in named:
                need(V.isdisjoint([x,y]),"incident edges")
                V.update([x,y]);order.append(label);selected.add(j)
                include(b.get("edge_signals",{}).get(label,{}))
                w*=num(m);cost+=num(c)
        need(order==ids and set(b.get("staff",b.get("inside")))<=V,"edge order or coverage")
        for u in V.intersection(b.get("slots",b.get("ports"))):
            resources.append(u);include(b.get("signals",{}).get(u,{}))
    U=names(resources)
    return selected,(U,*effects),w,cost

def unpack(k,b,tokens):
    picked=[int(x.split(".")[1]) for x in tokens if x.endswith(".1.0")]
    if k=="options":
        need(len(picked)==1,"option count")
        return list(b["options"][picked[0]]["ids"])
    if k=="paths":
        edges=[b["arcs"][j] for j in picked]
        out={e["src"]:e for e in edges};u,t=b["demand"]
        answer=[]
        for _ in edges:
            need(u in out,"path not a chain")
            a=out.pop(u);answer.append(a["id"]);u=a["dst"]
        need(u==t,"wrong target")
        return answer
    G=b.get("offers",b.get("edges"))
    return [G[j][0] for j in picked]

def translate(d,a,f,back=False,*,limit=40000,arc_limit=120000,prepared=None):
    p=verify_front(d,f,limit=limit,arc_limit=arc_limit) if prepared is None else prepared
    native=f["format"]=="native-1"
    _,L=parse(d)
    A=deepcopy(a); archive=A["archive"]
    need(type(archive) is list,"archive")
    if A["plan"] is None:
        need(archive==[],"negative archive")
        return A
    rows=A["plan"]["rows"]
    need(len(rows)==len(archive),"row count")
    arcs={e["id"]:e for e in p["arcs"]}
    def encode(i,k,ids,picked):
        if native: return ids
        x=0; tags=[]
        if k=="options": decisions=[(next(iter(picked)),1)]
        else:
            cut=f["cuts"][i]
            decisions=[(j,int(j in picked)) for j in range(len(cut["layers"]))]
            decisions.append((len(decisions),0))
        u,v=p["demands"][i]
        for j,r in decisions:
            ident=f"{i}.{j}.{x}.{r}."
            t=0
            while ident+str(t) in arcs:
                name=ident+str(t);tags.append(name)
                need(arcs[name]["src"]==u,"broken trace")
                u=arcs[name]["dst"];t+=1
            need(t>0,"missing transition")
            if k!="options" and j<len(cut["layers"]): x=cut["layers"][j][x][r]
        need(u==v,"no accepting state")
        return tags
    raw=[];jobs=set()
    for row,line in zip(rows,archive):
        need(type(line) is list and len(line)==len(L),"leaf count")
        original=[];U=set(); F=set();K=set();T=set();charge=Q(0)
        for i,((k,b),section) in enumerate(zip(L,line)):
            ids=unpack(k,b,section) if back and not native else section
            chosen,key,w,c=raw_leaf(k,b,ids)
            tokens=encode(i,k,ids,chosen)
            if back: need(tokens==section,"noncanonical trace")
            line[i]=ids if back else tokens
            original.append(tuple(ids))
            need(not (key[0]&U),"resource collision")
            U.update(key[0]);F.update(key[1]);K.update(key[2]);T.update(key[3]);charge+=c
            if not native:
                # Compare the actual chain with the original leaf, including its raw mass.
                w2=Q(1);c2=Q(0);Z=[set() for _ in range(4)]
                for token in tokens:
                    a0=arcs[token];w2*=Q(a0["weight"]);c2+=Q(a0["cost"])
                    if "channel" in a0:
                        need(a0["channel"] not in Z[0],"charge repeated")
                        Z[0].add(a0["channel"])
                    for S,t in zip(Z[1:],("fail","cool","tasks")):S.update(a0.get(t,[]))
                need((w,c,key)==(w2,c2,tuple(Z)),"source data changed")
        need(U>=set(d.get("must",[])) and charge==num(row["cost"]),"invalid source cost or mandatory use")
        need((F,K,T)==tuple(names(row[x]) for x in ("fail","cool","tasks")),"source signals")
        jobs.update(T);raw.append(tuple(original))
    need(len(set(raw))==len(raw),"repeated source row")
    for I,cap in d.get("limits",[]):
        need(len({tuple(r[i] for i in I) for r in raw})<=cap,"source projection")
    assignment=A["plan"]["assignment"]
    need(assignment.keys()==jobs and all(v in d["eligible"][x] for x,v in assignment.items()),"dispatch")
    need(all(z<=d["pools"][v] for v,z in Counter(assignment.values()).items()),"shared capacity")
    return A
