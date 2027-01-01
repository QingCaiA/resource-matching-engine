"""Recognition only. No filename, result, graph trial or menu is used."""
from .syntax import need, validate_input, num
from collections import defaultdict
from math import prod
import re

class Unsupported(ValueError): pass
class Limit(Exception): pass
class Undecided(Exception): pass

def require(ok, reason):
    if not ok: raise Unsupported(reason)

def translate(x):
    # Preserve PIVOT wire v1's order in the delivered archive, including E8,E9.
    need(type(x)==dict and set(x)==set("events kind mixed pilot seats H B blind".split())
         and x["kind"]=="pivot-v1","pivot-v1 fields")
    E=x['events']; P=x['pilot']
    need(type(E)==dict and len(E)>1 and type(P)==str and P in E and
         type(x['blind'])==type(x['mixed'])==bool,"fields")
    need(type(x['seats'])==type(x['H'])==int and 0<=x['H']<=4 and x['seats']>=len(E),"bounds")
    need(x['B'] is None or type(x['B'])==int,"integer budget")
    for i,js in E.items():
        need(type(i)==str and re.fullmatch('E[1-9][0-9]*',i) and type(js)==list and
             all(type(j)==int and j>0 for j in js) and len(js)==len(set(js)),"incidence")
    order=[P]+sorted(set(E)-{P},key=lambda i:int(i[1:]))
    if len(E)>=4 and {'E8','E9'}<=set(order[1:]):
        order=[i for i in order if i not in {'E8','E9'}]+['E8','E9']
    A=[]; tasks={}
    for i in order:
        for j in E[i]:
            g=(j-1)%4
            f=([],["A"],["B"],["A","B"])[g] if i==P else []
            c=[6,2,3,0][g] if i==P else ((int(i[1:])*j+1)%4 if x['mixed'] else 0)
            w=[1,1,1,9][g] if i==P else 1+(int(i[1:])+j)%3
            t=f'p{j}'
            tasks[t]=['S']
            A.append(dict(id=i+'/'+t,src=i,dst=i+'!',cost=c,weight=w,fail=f,channel=t,tasks=[t]))
    d=dict(domain='paths',arcs=A,demands=[[i,i+"!"] for i in order],pools={'S':x['seats']},eligible=tasks,
           bans=['A','B'],H=x['H'],B=x['B'],limits=[[list(range(1,len(E))),1]],
           rule=dict(initial=[0,1],layers=[[dict(ban=b,obs='?' if x['blind'] else b,edges=[dict(to=0)]) for b in ['A','B']]]))
    validate_input(d)
    return d

def original(x):
    if type(x)==dict and x.get("kind")=="pivot-v1": return translate(x)
    require(type(x)==dict and x.get('domain')=='paths','paths or pivot-v1 required')
    validate_input(x)
    return x

def assign(d,tasks):
    # One concrete deployment on the original pools.
    tasks=sorted(tasks); occupants={}
    def aug(t,seen):
        for p in d['eligible'][t]:
            for j in range(min(d['pools'][p],len(tasks))):
                x=p,j
                if x in seen: continue
                seen.add(x)
                if x not in occupants or aug(occupants[x],seen):
                    occupants[x]=t
                    return True
        return False
    for t in tasks:
        if not aug(t,set()): return None
    return {t:p for (p,j),t in occupants.items()}

def group(a,bans):
    return sum(1<<bans.index(b) for b in a.get("fail",()))


