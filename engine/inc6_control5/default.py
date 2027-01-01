"""Single coverage pass for time and memory, no relaxed-table probe."""
from .hz_common import *
from .wire import bind,oldmode
from .hz_local import prepare,tables,targets,recover,match,union
from .hz_index import Index,descriptor
from .copies import menu
from .synthesis import Game
from .hz_play import optimize

def build(d,mode,P,full,mon,clock,queries):
    R=prepare(d,mon); R.clones=bool(P and P.clones)
    clock('static_compile')
    a=dict(n=R.n,archive=[],plan=None,audit=None)
    levels=[];games=[];visits=0
    for h in range(1,min(R.n,d['H'])+1):
        mon.cap('arity',h)
        R.menu=menu(R,h,mon)
        clock('row_identity')
        levels.append(tables(R,h,mon))
        clock('cover_with_pointers')
        best=None
        for key,C,ptr in R.root.db:
            x=targets(key[4],C,R.square)
            if x is None: continue
            clock('weights')
            arch,rows=recover(R,ptr,C,x)
            clock('candidate_recovery')
            if P:
                g=Game(d['rule'],rows,P,mode,mon)
                v,policy=g.solve()
                stats=dict(counts=dict(g.stats),phases_ns=dict(g.times))
            else:
                v,policy,stats=optimize(d['rule'],rows,oldmode(mode),None,mon)
            games.append(stats);visits+=1
            clock('control')
            if v is None or R.bound is not None and v>R.bound or best is not None and v>=best:continue
            best=v; a['archive']=arch
            assignment=match(d,union(frozenset(x['tasks']) for x in rows))
            a['plan']=dict(rows=rows,bans=d['bans'],assignment=assignment,policy=policy,value=str(v))
            clock('assign')
        clock('weights')
        if best is not None:break
    idx=Index(d,mon,R) if full or queries else None
    a['audit']=idx.expand() if full else descriptor(d)
    clock('history')
    p=dict(format='MEMORY5/cover',contract=bind(d,mode,P,full),front=None,proof=dict(square=str(R.square),levels=levels))
    clock('cover_issue')
    return a,p,dict(controllers=games,visits=visits,copy_passes=len(levels) if R.clones else 0,search=mon.report()),idx
