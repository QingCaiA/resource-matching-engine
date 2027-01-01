"""Checked finite restriction by reverse delta to a certified ordinary parent."""
from fractions import Fraction as Q
from collections import defaultdict
from copy import deepcopy
from inc6_core5.uc_contract import fields,need,blob,validate_input,num,nat
from inc6_core5.wire import delta,apply_delta
from inc6_core5.protocol import Meter
from inc6_control5.hz_index import descriptor
from inc6_control5.wire import parse
from inc6_memory6 import view
def without(x,*names):return {k:v for k,v in x.items() if k not in names}
def pairs(xs,ys):
    need(len(xs)==len(ys),'different sizes')
    return zip(xs,ys)

def compare(o,d):
    relax=('B','H','limits','tree','rule','arcs','pools','eligible','must')
    need(blob(without(o,*relax))==blob(without(d,*relax)),'static contract')
    need(o['H']>=d['H'],'length relaxation')
    need(set(o.get('must',[]))<=set(d.get('must',[])),'mandatory')
    for k,v in d['pools'].items():need(v<=o['pools'].get(k,-1),'pool capacity')
    for k,v in d['eligible'].items():need(k in o['eligible'] and set(v)<=set(o['eligible'][k]),'qualification')
    for I,b in o.get('limits',[]):
        need(d['H']<=b or any(set(I)<=set(J) and c<=b for J,c in d.get('limits',[])),'projection not implied')
    g=defaultdict(list)
    for a,b in pairs(o['arcs'],d['arcs']):
        need(blob(without(a,'cost'))==blob(without(b,'cost')),'arc fields')
        x,y=a['src'],a['dst'];u,v=num(a['cost']),num(b['cost'])
        g[x].append((y,u,v));g[y].append((x,-u,-v))
    lam=None
    def equation(u,v):
        nonlocal lam
        if not u:need(not v,'nonconstant shift')
        elif lam is None:lam=v/u;need(lam>0,'nonpositive scale')
        else:need(lam*u==v,'scale mismatch')
    p={}
    for x in g:
        if x in p:continue
        p[x]=(Q(0),Q(0));q=[x]
        for y in q:
            a,b=p[y]
            for z,u,v in g[y]:
                if z in p:equation(a+u-p[z][0],b+v-p[z][1])
                else:p[z]=(a+u,b+v);q.append(z)
    R,S=o['rule'],d['rule']
    need(R['initial']==S['initial'],'initial')
    fees=[]
    for A,B in pairs(R['layers'],S['layers']):
        obs={};first=None
        for a,b in pairs(A,B):
            need(a['ban']==b['ban'] and obs.setdefault(a['obs'],b['obs'])==b['obs'],'not a coarsening')
            for e,f in pairs(a['edges'],b['edges']):
                need(blob(without(e,'fee'))==blob(without(f,'fee')),'transition')
                x,y=num(e.get('fee',0)),num(f.get('fee',0))
                if first is None:first=x,y
                equation(x-first[0],y-first[1])
        fees.append(first)
    lam=lam or Q(1)
    h={v:b-lam*a for v,(a,b) in p.items()}
    C=sum((h.get(t,0)-h.get(s,0) for s,t in d['demands']),Q(0))
    J=C*len(fees)+sum(b-lam*a for a,b in fees)
    need(o.get('B') is None or d.get('B') is not None and num(d['B'])<=lam*num(o['B'])+J,'budget relaxation')
    return lam,C,J

def details(o,d,old,coeff,r):
    lam,C,J=coeff
    audit=[dict(z,cost=None if z['cost'] is None else str(lam*num(z['cost'])+C)) for z in old['audit']]
    answer=dict(n=old['n'],archive=[],plan=None,audit=descriptor(d) if r.get('ledger')=='index' else audit)
    if old['plan'] is None:return answer,None
    k=len(old['archive']);v=lam*num(old['plan']['value'])+J
    if k>d['H']:return answer,None
    if d.get('B') is not None and v>num(d['B']):
        need(k==d['H'],'longer lengths still possible')
        return answer,None
    return answer,(k,v)

def verify(d,r,a,q,limits,check,digest):
    fields(q,'source route tree lower evidence')
    need(r.get('mode','finite')=='finite' and q['route'] in ('binary','identity','profile','chains','joint'),'nonordinary parent')
    o=apply_delta(d,q['source'])
    validate_input(o)
    need(len(o['rule']['layers'])<=32,'requires an ordinary finite parent')
    old=q['lower']
    cp=dict(format='DEFAULT5',input=digest(o),answer=digest(old),front=dict(format='native-1'),
            route=q['route'],tree=q['tree'],proof=q['evidence'])
    report=check(o,old,cp,limits=limits)
    coeff=compare(o,d)
    expected,goal=details(o,d,old,coeff,r)
    fields(a,'n plan archive audit')
    need(nat(a['n'])==old['n'] and blob(a['audit'])==blob(expected['audit']),'ledger transport')
    m=Meter(limits)
    if any(o.get(x)!=d.get(x) for x in ('eligible','pools','must')):
        from inc6_core5.raw_audit import reverse_leaves,statistics
        n,_=statistics(d,reverse_leaves(d,m),m)
        need(n==old['n'],'lost original rows')
    if goal is None:need(a['plan'] is None and a['archive']==[],'negative conclusion only')
    else:
        k,v=goal
        need(len(a['archive'])==k and num(a['plan']['value'])==v,'matching upper witness')
        if r.get('memory') is not None or r.get('ledger')=='index':
            from inc6_control5.checker import verify_fixed
            D,_,I=view(d);full=r.get('ledger')!='index'
            w=dict(a,archive=[[row[j] for j in I] for row in a['archive']],audit=a['audit'] if full else descriptor(D))
            need(verify_fixed(dict(problem=D,request=dict(memory=r.get('memory'),full=full)),w),'fixed witness')
        else:
            from inc6_core5.raw_audit import inspect_raw
            inspect_raw(d,a,m)
    return dict(parent=report,coefficients=list(map(str,coeff)),counts=dict(m.c))

def propose(d,r,snapshot,mon,log):
    o,old,route,tree,evidence=snapshot
    coeff=compare(o,d)
    a,goal=details(o,d,old,coeff,r)
    log['coefficients']=list(map(str,coeff))
    if goal is not None:
        from inc6_core5.compile_paths import match
        lam,C,J=coeff
        k,v=goal
        plan=deepcopy(old['plan'])
        for row in plan['rows']:row['cost']=str(lam*num(row['cost'])+C)
        tasks={x for row in plan['rows'] for x in row['tasks']}
        plan['assignment']=match(d,tasks)
        need(plan['assignment'] is not None,'lost assignment')
        if r.get('memory') is not None:
            from inc6_control5.synthesis import Game
            g=Game(d['rule'],plan['rows'],parse(r['memory']),'finite',mon)
            cost,plan['policy']=g.solve()
            log['controller']=dict(g.stats)
            need(cost==v,'fixed table misses lower bound')
        else:
            for A,B in pairs(o['rule']['layers'],d['rule']['layers']):
                need(all(x['obs']==y['obs'] for x,y in pairs(A,B)),'rebuild changed ordinary policy')
        plan['value']=str(v)
        a.update(archive=deepcopy(old['archive']),plan=plan)
    q=dict(source=delta(d,o),route=route,tree=tree,lower=old,evidence=evidence)
    return a,q
