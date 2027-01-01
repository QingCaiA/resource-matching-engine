"""Verifier for one-day modular direction proofs. No producer dependencies."""
from .uc_contract import need,nat,num
from .protocol import unit

def verify_mod(d,root,K,gates,cap,entry,meter):
    need(len(entry)==5 and len(d['rule']['layers'])==1 and cap is not None,'mod domain')
    _,_,axis,q,cmds=entry
    need(nat(axis)<len(K) and 1<=nat(q)<=7 and type(cmds)==list and 1<=len(cmds)<=q,'mod parameters')
    rule=d['rule']; U=unit(d); layer=rule['layers'][0]
    groups={}
    for i in rule['initial']:
        s=layer[i]
        groups.setdefault(s['obs'],[]).append(s)
    limits={}
    for part in groups.values():
        options={}
        for j,(_,F,C) in enumerate(K):
            toll=[]
            for s in part:
                if s['ban'] in F:break
                ok=[num(e.get('fee',0)) for e in s['edges'] if
                    ('fail' not in e or F==set(e['fail'])) and ('cool' not in e or C==set(e['cool']))]
                if not ok:break
                toll.extend(ok)
            else:options[j]=max(toll)
        if len(options)==1:
            j,fee=options.popitem()
            D=(cap-fee)*U
            need(D.denominator==1,'cap units')
            limits[j]=min(int(D),limits.get(j,int(D)))
    need(axis in limits,'unforced axis')
    graph={}
    def get(i):
        if i not in graph:
            buckets={}
            for e in gates[i]:
                if e[0]=='P':
                    a,b=e[1:]
                    for x in get(a):
                        for y in get(b):
                            meter('trials');meter('mod_work')
                            buckets.setdefault((x+y)%q,[]).append((a,x,b,y))
                else:
                    meter('trials');meter('mod_work')
                    v=[int(z*U) for z in e[3][:len(K)]]
                    buckets.setdefault(v[axis]%q,[]).append(v)
            graph[i]=buckets
            meter.peak('width',len(buckets))
        return graph[i]
    live=set(get(root))
    for cmd in cmds:
        need(type(cmd)==list and cmd,'command')
        marked=len(cmd)==2 and type(cmd[1])==list
        if marked:
            mask,f=cmd
            need(0<nat(mask)<(1<<q),'residue mask')
            todo={x for x in range(q) if mask>>x&1}
            need(todo<=live,'class not active')
        else:f=cmd;todo=live.copy()
        need(len(f)==len(K) and all(nat(a)<=10000 and (not a or j in limits) for j,a in enumerate(f)) and any(f),'form')
        cache={}
        def lower(i,x):
            if (i,x) in cache:
                meter('mod_hits');return cache[i,x]
            choices=graph[i][x]
            meter('steps',len(choices));meter('mod_work',len(choices))
            def bill(e):
                if type(e)==list:return sum(t*p for t,p in zip(e,f))
                a,j,b,k=e
                return lower(a,j)+lower(b,k)
            v=min(map(bill,choices))
            cache[i,x]=v
            meter.peak('mod_cache_cells',len(cache))
            return v
        base=sum(limits[j]*f[j] for j in limits)
        dead=set()
        for r in sorted(todo):
            meter('mod_work');meter('steps')
            if lower(root,r)>base-f[axis]*((limits[axis]-r)%q):dead.add(r)
        need(dead and (not marked or dead==todo),'weak cut or wrong mask')
        live-=dead
        cache.clear()
    need(not live,'missing residue')
    meter('mod_roots')
