"""Business graph -> ONECOVER private chains."""
import json,hashlib
from fractions import Fraction as Q
from pathlib import Path
def need(ok,msg):
    if not ok:raise ValueError(msg)
def blob(o):return json.dumps(o,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False).encode()
def digest(o):return hashlib.sha256(blob(o)).hexdigest()
def unique(pairs):
    d=dict(pairs);need(len(d)==len(pairs),'duplicate key');return d
def read(p):return json.loads(Path(p).read_bytes(),object_pairs_hook=unique)
def save(p,x):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(blob(x)+b'\n')
class Limit(RuntimeError):pass
class Unsupported(ValueError):pass
class Rejected(ValueError):pass
def parse(g):
    need(type(g)==dict,'object')
    if g.get('domain')!='conflict-1':raise Unsupported('conflict-1')
    need(g.keys()==set('domain ids edges reward den weight pivot lock spare B'.split()),'keys')
    ids=g['ids'];need(type(ids)==list and ids and all(type(k)==str and k for k in ids),'ids')
    n=len(ids);pos={v:i for i,v in enumerate(ids)};need(len(pos)==n,'duplicate id')
    for s in ['reward','weight']:
        need(type(g[s])==list and len(g[s])==n and all(type(z)==int and z>0 for z in g[s]),s)
    need(type(g['den'])==int and g['den']>0,'den')
    need(g['B'] is None or type(g['B']) in (int,str) and str(Q(g['B']))==str(g['B']),'budget')
    adj=[0]*n;need(type(g['edges'])==list,'edges')
    for e in g['edges']:
        need(type(e)==list and len(e)==2 and all(type(v)==str and v in pos for v in e),'edge')
        i,j=map(pos.get,e);need(i!=j and not adj[i]>>j&1,'simple graph')
        adj[i]|=1<<j;adj[j]|=1<<i
    p=g['pivot'];L=g['lock']
    need(type(L)==list and all(type(v)==str and v in pos for v in L) and len(set(L))==len(L),'lock')
    need(type(g['spare'])==int and 0<=g['spare']<=n,'spare')
    if p is None:need(not L and not g['spare'],'base')
    else:need(type(p)==str and p in pos,'pivot')
    if n>100 or sum(g['reward'])>=2**50:raise Limit('size')
    return adj,pos.get(p),sum(1<<pos[v] for v in L)
def positions(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b
def convert(g):
    A,p,L=parse(g);n=len(A);dual=p!=None
    bans=['off','on'] if dual else []
    d=dict(domain='paths',demands=[],arcs=[],H=2 if dual else 1,
           pools={'room':n+g['spare']} if dual else {},eligible={},bans=bans,limits=[],
           rule=dict(initial=list(range(len(bans) or 1)),layers=[[dict(obs=b or 'go',ban=b,edges=[dict(to=0)]) for b in bans or [None]]]))
    if L:d['limits']=[[list(positions(L)),1]]
    if g['B']!=None:d['B']=g['B']
    table=[]
    for i,v in enumerate(g['ids']):
        s,t='s'+str(i),'t'+str(i);d['demands'].append([s,t]);table.append([])
        for bit in (0,1):
            links=[str(min(i,j))+'/'+str(max(i,j)) for j in positions(A[i])] if bit else []
            key=f'{bit}@{v}';word=[]
            if dual:d['eligible'][key]=['room']
            for j in range(len(links)+1):
                end=t if j==len(links) else f'x{i}.{j}'
                a=dict(src=s if not j else f'x{i}.{j-1}',dst=end,id=key if not j else f'r{i}.{j}',
                       cost=str(Q(-g['reward'][i],g['den'])) if bit and not j else 0,
                       weight=g['weight'][i] if bit and not j else 1)
                if j<len(links):a['channel']=links[j]
                if dual and not j:a['tasks']=[key]
                if i==p and not j:a['fail']=[bans[1-bit]]
                word.append(a['id']);d['arcs'].append(a)
            table[-1].append(word)
    return d,table
def restore(g,t,a):
    out=[]
    for row in a['archive']:
        need(len(row)==len(t),'row length')
        out.append([g['ids'][i] for i,w in enumerate(row) if t[i].index(w)])
    return out
def result(a):return (len(a['archive']),a['plan']['value']) if a['plan'] else None
def query(a,y=(),ban=None):
    need(not y,'only empty history')
    col=next((r for r in a['audit'] if r['ban']==ban),None);need(col,'unknown query')
    if a['plan'] is None:return col['mass'],col['cost'],None
    live=[(Q(r['cost']),i,Q(r['x'])) for i,r in enumerate(a['plan']['rows']) if ban not in r['fail']]
    return str(sum(z[2] for z in live)),str(min(live)[0]),min(live)[1]
def recover(archive,j):
    need(type(j)==int and 0<=j<len(archive),'row index')
    return [list(w) for w in archive[j]]
def step(plan,memory,obs):
    need(type(memory)==int and memory==0,'one day')
    return tuple(plan['policy']['nodes'][0][obs])

