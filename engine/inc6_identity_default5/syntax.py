"""Shared syntax only. No solver routines."""
from fractions import Fraction as Q
from pathlib import Path
import json,re

def need(b,msg):
    if not b: raise ValueError(msg)

def num(x):
    need(type(x) is int or (type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?",x)),"exact n or n/d required")
    return Q(x)

def nat(x):
    need(type(x) is int and x>=0,"natural required")
    return x

def names(a):
    need(type(a) is list and all(type(x) is str and x for x in a) and len(set(a))==len(a),"distinct names")
    return set(a)

def fields(d,required,opt=""):
    need(type(d) is dict and set(required.split())<=d.keys()<=set((required+" "+opt).split()),"unexpected fields")

def validate_input(d):
    fields(d,"domain demands arcs pools eligible bans H rule","tree must B limits")
    need(d["domain"]=="paths","requires paths with finite rule")
    nat(d["H"])
    if d.get("B") is not None: num(d["B"])
    bans=names(d["bans"])
    names(d.get("must",[]))
    need(type(d["eligible"]) is dict and type(d["pools"]) is dict,"deployment")
    tasks=names(list(d["eligible"]))
    pools=names(list(d["pools"]))
    for c in d["pools"].values(): nat(c)
    for q in d["eligible"].values(): need(names(q)<=pools,"unknown pool")
    need(type(d["arcs"]) is list,"arcs")
    ids=set()
    for a in d["arcs"]:
        fields(a,"src dst id cost weight","channel fail cool tasks")
        names([a["src"],a["dst"]])
        names([a["id"]])
        need(a["id"] not in ids,"duplicate arc id")
        ids.add(a["id"])
        num(a["cost"])
        need(num(a["weight"])>0,"weight")
        if a.get("channel") is not None: names([a["channel"]])
        names(a.get("cool",[]))
        need(names(a.get("fail",[]))<=bans and names(a.get("tasks",[]))<=tasks,"undeclared")
    D=d["demands"]
    need(type(D) is list and D,"demands")
    for pair in D: need(len(names(pair))==2,"pair")
    def walk(t):
        if type(t) is int: return [nat(t)]
        need(type(t) is list and len(t)==2,"binary tree")
        return walk(t[0])+walk(t[1])
    if d.get("tree") is not None: need(sorted(walk(d["tree"]))==list(range(len(D))),"tree leaves")
    need(type(d.get("limits",[])) is list,"limits")
    for g in d.get("limits",[]):
        need(type(g) is list and len(g)==2 and type(g[0]) is list and g[0],"group")
        need(all(nat(i)<len(D) for i in g[0]) and len(set(g[0]))==len(g[0]),"scope")
        nat(g[1])
    r=d["rule"]
    fields(r,"layers initial")
    L=r["layers"]
    need(type(L) is list and L and all(type(z) is list and z for z in L),"layers")
    I=r["initial"]
    need(type(I) is list and I and all(nat(i)<len(L[0]) for i in I) and len(set(I))==len(I),"initial")
    for t,layer in enumerate(L):
        for s in layer:
            fields(s,"obs ban edges")
            names([s["obs"]])
            need(s["ban"] is None or s["ban"] in bans,"hidden ban")
            need(type(s["edges"]) is list,"edges")
            for e in s["edges"]:
                fields(e,"to","fee fail cool")
                need(nat(e["to"])<(len(L[t+1]) if t+1<len(L) else 1),"target")
                num(e.get("fee",0))
                need(names(e.get("fail",[]))<=bans,"guard")
                names(e.get("cool",[]))

def blob(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(",",":"),allow_nan=False).encode()

def read(path):
    def unique(items):
        obj=dict(items)
        need(len(items)==len(obj),"duplicate JSON key")
        return obj
    return json.loads(Path(path).read_text(encoding="utf-8-sig"),object_pairs_hook=unique)

def save(path,obj):
    Path(path).write_bytes(blob(obj)+b"\n")

def result(a):
    return None if a["plan"] is None else (len(a["plan"]["rows"]),a["plan"]["value"])

