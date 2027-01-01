"""Adversarial tests. Capped writes by explicit Mealy tables. Unrestricted by signal blocks."""
from .hz_common import *
from itertools import product

def moves(s,row):
    f,k,x,c=row
    if s["ban"] in f: return []
    return [(e["to"],c+num(e.get("fee",0))) for e in s["edges"]
            if f==frozenset(e.get("fail",f)) and k==frozenset(e.get("cool",k))]

