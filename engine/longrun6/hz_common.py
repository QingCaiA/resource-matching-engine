"""Shared syntax, resource limits and type conventions. Python >=3.11."""
import sys, json, hashlib, importlib.util
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from .uc_contract import read, save, blob, num, fields, nat, names, need, validate_input, result

Z=frozenset()
class Limit(Exception): pass
class Unsupported(Exception): pass

def compile_game(rule,rows):
    """Convert to public observation and action-indexed hidden relations."""
    C=[Q(x['cost']) for x in rows]
    X=[(set(x['fail']),set(x['cool'])) for x in rows]
    compatible=[[not (k&r) for f,r in X] for _,k in X]+[[True]*len(X)]
    layers=[]
    for L in rule['layers']:
        layer=[]
        for s in L:
            acts=[]
            for f,k in X:
                acts.append(tuple((e['to'],Q(e.get('fee',0))) for e in s['edges']
                   if s['ban'] not in f and ('fail' not in e or set(e['fail'])==f)
                   and ('cool' not in e or set(e['cool'])==k)))
            layer.append((s['obs'],acts))
        layers.append(layer)
    return layers,compatible,C

def weights(eqs,h):
    from .decide import unique_system
    eq=[(tuple(m>>j&1 for j in range(h))+(0,),w) for m,w in eqs.items()]
    for k in range(1,h+1):
        for S in combinations(range(h),k):
            sol=unique_system(eq+[(tuple(int(j==i) for j in range(h))+(-1,),0) for i in S],h+1)
            if sol and sol[-1]>0 and min(sol[:-1])>=sol[-1]: return sol[:-1]
