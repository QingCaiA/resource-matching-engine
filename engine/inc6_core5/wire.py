"""Minimum wire length for a restricted JSON-tree grammar. External data are never executable."""
from .uc_contract import blob,need,nat,fields
from hashlib import sha256

def bits(x):return 8*len(blob(x))
def digest(x):return sha256(blob(x)).hexdigest()
def choose(a,b):return a if bits(a)<=bits(b) else b

def script(x,y):
    if blob(x)==blob(y):return []
    full=[0,y]
    if type(x)==type(y)==dict and x.keys()==y.keys():
        edits={}
        for k in y:
            c=script(x[k],y[k])
            if c:edits[k]=c
        return choose(full,[1,edits])
    if type(x)==type(y)==list:
        edits=[]
        for j,v in enumerate(y):
            c=script(x[j],v) if j<len(x) else [0,v]
            if c:edits.append([j,c])
        return choose(full,[2,len(y),edits])
    return full

def read_script(x,c):
    if c==[]:return x
    need(type(c) is list and c and type(c[0]) is int,"edit syntax")
    if c[0]==0:
        need(len(c)==2,"whole edit")
        return c[1]
    if c[0]==1:
        need(type(x) is dict and len(c)==2 and type(c[1]) is dict and c[1].keys()<=x.keys(),"field edit")
        return {k:read_script(v,c[1][k]) if k in c[1] else v for k,v in x.items()}
    need(c[0]==2 and len(c)==3 and type(x) is list and type(c[2]) is list,"list edit")
    n=nat(c[1]);y=x[:n];prev=-1
    for pair in c[2]:
        need(type(pair) is list and len(pair)==2,"pair")
        i=nat(pair[0]);edit=pair[1]
        need(prev<i<n and i<=len(y),"missing or repeated edit")
        if i==len(y):
            need(type(edit) is list and edit and edit[0]==0,"appended value")
            y.append(read_script(None,edit))
        else:y[i]=read_script(y[i],edit)
        prev=i
    need(len(y)==n,"missing suffix")
    return y

def delta(p,q):return dict(base=digest(p),edit=script(p,q))
def apply_delta(p,patch):
    fields(patch,"base edit")
    need(patch["base"]==digest(p),"wrong base")
    y=read_script(p,patch["edit"])
    need(blob(delta(p,y))==blob(patch),"noncanonical patch")
    return y
def transmit(proof,patch=None):
    return proof if patch is None else choose(proof,patch)
