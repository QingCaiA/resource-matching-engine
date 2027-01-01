"""Invertible archive mapping. Also re-evaluates source objects without diagram labels."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from .schema import parse,names,need,num,blob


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

