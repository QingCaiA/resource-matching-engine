"""Syntax only. Named resources are global, vertex identities are leaf-local."""
from copy import deepcopy
from ..uc_contract import need, names, fields, num, validate_input, nat, blob

class Unsupported(ValueError): pass
class Limit(OverflowError): pass
def guard(b,why):
    if not b: raise Limit(why)

def legacy(bans):
    bans=[None,*bans]
    states=list(range(len(bans)))
    return {"initial":states,"layers":[[
        dict(obs=str(i),ban=x,edges=[{"to":j} for j in (states if t<2 else [0])])
        for i,x in enumerate(bans)] for t in range(3)]}

def signals(d,z,extra=""):
    fields(z,"","fail cool tasks "+extra)
    for a in ("fail","cool","tasks","use"): names(z.get(a,[]))
    need(set(z.get("fail",[]))<=set(d["bans"]) and set(z.get("tasks",[]))<=d["eligible"].keys(),"unknown name")

def parse(d):
    need(type(d) is dict and type(d.get("domain")) is str,"domain")
    typ=d["domain"]
    spec={"paths":"arcs demands","matching":"blocks","schedule":"teams","options":"blocks","mixed":"leaves"}
    if typ not in spec: raise Unsupported("domain")
    req=spec[typ]; fields(d,"domain pools eligible bans H "+req,"tree limits must B rule")
    h=deepcopy({k:v for k,v in d.items() if k not in req.split()})
    h["domain"]="paths"
    if "rule" not in h: h["rule"]=legacy(d["bans"])
    if typ=="paths":
        p=dict(h,arcs=d["arcs"],demands=d["demands"])
        validate_input(p)
        return h,[("paths",dict(arcs=d["arcs"],demand=q)) for q in d["demands"]]
    L=d[req]
    need(type(L) is list and L,"need at least one leaf")
    validate_input(dict(h,arcs=[],demands=[["a","b"]]*len(L)))
    leaves=[]
    for raw in L:
        need(type(raw) is dict,"leaf")
        b=dict(raw); kind=b.pop("kind",None) if typ=="mixed" else typ
        if kind=="paths":
            fields(b,"arcs demand")
            validate_input(dict(h,tree=None,limits=[],arcs=b["arcs"],demands=[b["demand"]]))
        elif kind=="options":
            fields(b,"options"); ids=set()
            need(type(b["options"]) is list,"options")
            for z in b["options"]:
                fields(z,"cost weight ids","use fail cool tasks")
                num(z["cost"]); need(num(z["weight"])>0,"weight")
                names(z["ids"]); k=tuple(z["ids"])
                need(k not in ids,"ambiguous option id")
                ids.add(k)
                signals(d,{t:v for t,v in z.items() if t not in ("ids","cost","weight")},"use")
        elif kind in ("matching","schedule"):
            sched=kind=="schedule"
            fields(b,"staff slots offers" if sched else "inside ports edges","signals edge_signals")
            I,P,G=[b[t] for t in (("staff","slots","offers") if sched else ("inside","ports","edges"))]
            inside=names(I); ports=names(P)
            need(not inside&ports and type(G) is list,"vertex lists or edges")
            ids=set()
            for e in G:
                need(type(e) is list and len(e)==5,"edge")
                r,u,v,c,w=e
                names([r]); need(r not in ids,"duplicate edge"); ids.add(r)
                need(names([u,v])<=inside|ports and (not sched or (u in inside and v in ports)),"endpoint")
                num(c); need(num(w)>0,"edge weight")
            for k,S in (("signals",ports),("edge_signals",ids)):
                sig=b.get(k,{})
                need(type(sig) is dict and sig.keys()<=S,"signal domain")
                for z in sig.values(): signals(d,z,"use" if k=="edge_signals" else "")
            # One edge contributes each exclusive resource at most once.
            for r,u,v,_,_ in G:
                need(not (ports&{u,v}&set(b.get("edge_signals",{}).get(r,{}).get("use",[]))),"port charged twice")
        else: raise Unsupported("leaf kind")
        leaves.append((kind,b))
    return h,leaves

def topology(kind,b):
    if kind=="paths":
        return [(z["src"],z["dst"]) for z in b["arcs"]]
    return [(e[1],e[2]) for e in b["offers" if kind=="schedule" else "edges"]]

def describe(d):
    _,leaves=parse(d)
    out=[]
    for k,b in leaves:
        if k=="options":
            out.append(dict(kind=k,size=len(b["options"]),width=0))
            continue
        G=topology(k,b)
        first={};last={};delta=[0]*(len(G)+1)
        for i,pair in enumerate(G):
            for v in pair:
                first.setdefault(v,i);last[v]=i
        for v,i in first.items():
            delta[i]+=1; delta[last[v]]-=1
        z=w=0
        for x in delta:
            z+=x; w=max(z,w)
        out.append(dict(kind=k,size=len(G),width=w))
    return out
