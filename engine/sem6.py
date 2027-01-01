"""SEM6/1. Restores original IDs, audits the source contract, replays original-order services."""
from pathlib import Path
import sys, json, argparse
from copy import deepcopy
from collections import Counter
from time import perf_counter_ns as tick
HERE=Path(__file__).resolve().parent
if str(HERE) not in sys.path: sys.path.insert(0,str(HERE))
import base5 as E
from base5 import (read,save,result,query,recover,step,blob,digest,size,Limit,Unsupported,
                   Rejected,Inconclusive,Stop,Meter,fields,need,apply_delta,delta,transmit)
from sem6_nf import derive,raw_leaf,num
from core5.uc_contract import nat,names

def normalize(raw):
    return derive(raw)[:2]

def _rebuild(raw,target,cert):
    t,c,mp=derive(raw,True)
    need(blob(c)==blob(cert) and blob(t)==blob(target),"unproved normalization")
    return mp

def check_normalization(raw,target,cert):
    try: _rebuild(raw,target,cert); return True
    except E.LIMITS as e: raise Limit(str(e)) from e
    except Exception as e: raise Rejected(str(e)) from e

def _line(line,L,words,n,back):
    if not words: return deepcopy(line)
    need(type(line)==list and len(line)==(n if back else len(L)),"line width")
    output=[[] for _ in range(len(L) if back else n)]
    p=[0]*n
    for i,j,opts in words:
        k,b=L[j]
        if back:
            match=[w for w in opts if line[i][p[i]:p[i]+len(w[1])]==w[1]]
            need(len(match)==1,"source word")
            a,t=match[0]; p[i]+=len(t); output[j].extend(a)
        else:
            a=line[j]
            if k in ("matching","schedule"):
                letters={x for w,_ in opts for x in w}
                a=[x for x in a if x in letters]
            match=[t for w,t in opts if w==a]
            need(len(match)==1,"target word")
            output[i].extend(match[0])
    if back:
        need(p==list(map(len,line)),"trailing symbol")
        for j,(k,b) in enumerate(L):
            if k in ("matching","schedule"):
                pos={r[0]:i for i,r in enumerate(b.get("edges",b.get("offers")))}
                output[j].sort(key=pos.__getitem__)
    return output

def _map(raw,target,mp,a,back):
    L,W=mp
    z=deepcopy(a)
    if not W: return z
    d=raw.get("problem",raw); t=target["problem"]
    z["archive"]=[_line(line,L,W,len(t["demands"]),back) for line in z["archive"]]
    if d["bans"]!=t["bans"]:
        B=d["bans"] if back else t["bans"]
        need(isinstance(z["audit"],list) and all(not c["y"] for c in z["audit"]),"dual order")
        z["audit"].sort(key=lambda c:[None,*B].index(c["ban"]))
        if z["plan"] is not None: z["plan"]["bans"]=list(B)
    return z

def restore(raw,target,cert,target_answer):
    return _map(raw,target,_rebuild(raw,target,cert),target_answer,True)

def encode(raw,target,cert,a):
    mp=_rebuild(raw,target,cert)
    b=_map(raw,target,mp,a,False)
    need(blob(_map(raw,target,mp,b,True))==blob(a),"noncanonical source archive")
    return b

def _source(raw,L,a):
    fields(a,"plan audit n archive");nat(a["n"])
    if not L: return
    d=raw.get("problem",raw)
    p=a["plan"]; rows=a["archive"]; need(type(rows)==list,"archive")
    if p is None:
        need(not rows,"negative archive")
        return
    need(p["bans"]==d["bans"] and 0<len(rows)==len(p["rows"])<=d["H"],"raw table")
    jobs=set()
    for r,line in zip(p["rows"],rows):
        need(type(line)==list and len(line)==len(L) and num(r["x"])>0,"positive row")
        U=set(); sets=[set(),set(),set()]; cost=0
        for (k,b),ids in zip(L,line):
            _,(u,*effects),w,c=raw_leaf(k,b,ids)
            need(U.isdisjoint(u),"resource collision");U.update(u);cost+=c
            for A,B in zip(sets,effects): A.update(B)
        need(set(d.get("must",[]))<=U and num(r["cost"])==cost,"must or cost")
        need(sets==[names(r[k]) for k in ("fail","cool","tasks")],"observable effects")
        jobs.update(sets[2])
    need(len(set(map(blob,rows)))==len(rows),"duplicate original")
    for S,b in d.get("limits",[]):
        need(len({tuple(tuple(row[i]) for i in S) for row in rows})<=b,"raw limit")
    A=p["assignment"]
    need(A.keys()==jobs and all(v in d["eligible"][k] for k,v in A.items()),"raw assignment")
    need(all(n<=d["pools"][v] for v,n in Counter(A.values()).items()),"raw capacity")

def serve_raw(raw,a,clock=lambda k: None):
    src,rule,r=E.unpack(raw)
    if ("histories" in r or "originals" in r) and type(a["audit"])==dict:
        # Keep ordinary point queries on the certified internal index. Rebuild ranking
        # directly on the unpermuted source, including the user's tree and pool order.
        s=E.serve(a,{k:v for k,v in r.items() if k not in ("histories","originals")},clock,raw=raw)
        orig=dict(a,audit=E.cw.descriptor(src))
        other=E.serve(orig,dict(queries=[],recover=[],histories=r.get("histories",[]),
                                originals=r.get("originals",[])),clock,raw=raw)
        s.update({k:other[k] for k in ("histories","originals")})
        return s
    return E.serve(a,r,clock,raw=raw)

def _reverse(raw,a,p,limits=None,service=None,inner=True):
    t=tick()
    M=Meter(limits);M.check("bits",sum(map(size,(raw,a,p)))+(0 if service is None else size(service)))
    fields(p,"format norm answer inner")
    need(p["format"]=="SEM6" and p["answer"]==digest(a),"wrong envelope")
    target,c,mp=derive(raw,True)
    need(blob(c)==blob(p["norm"]),"source binding")
    b=_map(raw,target,mp,a,False)
    need(blob(_map(raw,target,mp,b,True))==blob(a),"archive round trip")
    _source(raw,mp[0],a)
    need(p["inner"]["input"]==digest(target) and p["inner"]["answer"]==digest(b),"inner binding")
    u=tick()
    detail=E.check(target,b,p["inner"],limits=limits) if inner else {}
    v=tick()
    if service is not None:
        need(blob(serve_raw(raw,a))==blob(service),"original service")
    return dict(ok=True,source_ns=u-t,inner_ns=v-u,service_ns=tick()-v,detail=detail)

def check(raw,a,p,*,limits=None,service=None):
    try: return _reverse(raw,a,p,limits,service)
    except E.LIMITS as e: raise Limit(str(e)) from e
    except E.MAYBE as e: raise Inconclusive(str(e)) from e
    except Exception as e: raise Rejected(str(e)) from e

def verify_all(raw,a,p,*,limits=None,service=None):
    return check(raw,a,p,limits=limits,service=service)["ok"]
verify=verify_all

def verify_service(raw,a,p,service,*,limits=None):
    if type(service)!=dict: raise Rejected("missing service")
    return verify_all(raw,a,p,limits=limits,service=service)

def receive(raw,a,packet,base=None,*,limits=None):
    try:
        p=apply_delta(base,packet) if "edit" in packet else packet
        return verify_all(raw,a,p,limits=limits)
    except E.LIMITS as e: raise Limit(str(e)) from e
    except E.MAYBE as e: raise Inconclusive(str(e)) from e
    except Exception as e: raise Rejected(str(e)) from e

def _run(raw,limits,session):
    start=last=tick();ns={};m=dict(ns=ns,forward=0,attempts=[],retained_bits=session.cache_bits() if session else 0)
    def clock(k):
        nonlocal last
        now=tick();ns[k]=ns.get(k,0)+now-last;last=now
    stage="read"
    try:
        M=Meter(limits);inp=size(raw);M.check("bits",inp);m["limits"]=M.limits
        E.unpack(raw)
        clock("validate_raw")
        stage="normalize"
        target,c,mp=derive(raw)
        m.update(normalization=c["kind"],reductions=c["stats"],target=digest(target))
        clock("normalize")
        stage="engine"
        fresh={}
        z=E._run(target,limits=limits,cache=(session._menus,fresh) if session else None)
        inside=m["inner"]=z.pop("metrics")
        for k in ("route","forward","attempts","counts","cache","chain_skip","stats","review","cost","domain"):
            if k in inside: m[k]=inside[k]
        clock("engine")
        if "answer" in z:
            stage="restore"
            a=_map(raw,target,mp,z["answer"],True)
            clock("original_ids")
            p=dict(format="SEM6",norm=c,answer=digest(a),inner=z["attachments"])
            clock("issue")
            stage="verify"
            # E._run just checked this exact inner proof. Still require byte equality
            # of the inverse and recompute the entire source witness.
            need(blob(_map(raw,target,mp,a,False))==blob(z["answer"]),"inverse")
            m["source_review"]=_reverse(raw,a,p,limits,inner=False)
            clock("source_check")
            stage="service"
            s=serve_raw(raw,a,clock)
            clock("raw_service")
            stage="measure"
            b=m["bits"]=dict(input=inp,target=size(target),front=size(c),answer=size(a),
                proof=size(p),inner=size(p["inner"]),core=size(p["inner"]["proof"]),
                archive=size(a["archive"]),ledger=size(a["audit"]),service=size(s))
            b["total"]=inp+b["answer"]+b["proof"]+b["service"]
            M.check("bits",b["total"]);clock("measure")
            z.update(answer=a,attachments=p,certificate=p,service=s)
            m["answer"]=result(a)
            if session:
                stage="session"
                from core5.warm import footprint
                base=session._base
                candidate=delta(base,p) if base is not None else None
                packet=transmit(p,candidate)
                clock("patch")
                if packet is candidate: need(blob(apply_delta(base,packet))==blob(p),"reconstruction")
                clock("reconstruct")
                copy=json.loads(blob(p));retained=footprint([fresh,copy])
                b.update(cache_before=session._bits,cache_after=retained,old_proof=size(base) if base else 0,
                         patch=size(candidate) if candidate else None,packet=size(packet),
                         needs_base=packet is candidate,transmitted=b["total"]-b["proof"]+size(packet))
                session._base,session._menus,session._bits=copy,fresh,retained
                z["packet"]=packet;m["retained_bits"]=retained
                clock("cache_store")
    except Exception as e:
        clock("stop_"+stage)
        kind=("limit" if isinstance(e,E.LIMITS) else "unsupported" if isinstance(e,E.UNSUPPORTED)
              else "inconclusive" if isinstance(e,E.MAYBE) else "invalid" if stage in ("read","service") else "rejected")
        z=dict(status=kind,stage=stage,reason=f"{type(e).__name__}: {e}")
    m["status"]=z["status"];z["metrics"]=m;clock("account");m["total_ns"]=last-start
    return z

def run(raw,*,limits=None):return _run(raw,limits,None)
def solve(raw,**kw):
    z=run(raw,**kw)
    if "answer" not in z: raise Stop(z)
    return z["answer"],z["metrics"],z["attachments"]

class Session(E.Session):
    def run(self,raw,*,limits=None):return _run(raw,limits,self)

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("raw");cli.add_argument("--out");cli.add_argument("--verify");cli.add_argument("--limits")
    args=cli.parse_args()
    try:
        x=read(args.raw);limits=read(args.limits) if args.limits else None
        if args.verify:
            z=read(args.verify)
            verify_service(x,z["answer"],z["attachments"],z["service"],limits=limits)
            need(z["status"]==("optimal" if z["answer"]["plan"] else "infeasible"),"verdict")
            print("verified",result(z["answer"]))
        else:
            z=run(x,limits=limits); z.pop("certificate",None)
            if args.out: save(args.out,z);print(z["status"],z.get("reason",z["metrics"].get("answer")))
            else: print(blob(z).decode())
            if "answer" not in z: raise SystemExit(2)
    except Exception as e:
        print("limit" if isinstance(e,E.LIMITS) else "inconclusive" if isinstance(e,E.MAYBE)
              else "rejected" if args.verify else "invalid",str(e));raise SystemExit(2)
