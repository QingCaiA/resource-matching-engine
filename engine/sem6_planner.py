"""Adapter for a caller-provided PLANNER6 module. No imports of other workspaces."""
from copy import deepcopy
from time import perf_counter_ns as tick
import sem6 as S
from sem6 import blob,digest,size,need,fields,Rejected,Limit,Inconclusive,Unsupported
from core5.warm import footprint

def _caps(P,limits):
    base,caps=P.W.split(limits)
    return S.Meter(base),caps

def _over(c,k,x):
    if x>c[k]:raise Limit(f"{k} = {x} > {c[k]}")

def check(P,raw,a,p,*,limits=None,service=None):
    try:
        M,c=_caps(P,limits)
        _over(c,"proof_bits",size(p))
        M.check("bits",sum(map(size,(raw,a,p)))+(size(service) if service is not None else 0))
        fields(p,"format norm answer inner")
        need(p["format"]=="SEM6/P" and p["answer"]==digest(a),"outer binding")
        y,n,mp=S.derive(raw,True)
        need(blob(n)==blob(p["norm"]),"source mismatch")
        b=S._map(raw,y,mp,a,False)
        need(blob(S._map(raw,y,mp,b,True))==blob(a),"raw round trip")
        S._source(raw,mp[0],a)
        need(P.verify_all(y,b,p["inner"],limits=limits),"inner certificate")
        if service is not None:need(blob(service)==blob(S.serve_raw(raw,a)),"service")
        return True
    except S.E.LIMITS as e:raise Limit(str(e)) from e
    except S.E.MAYBE as e:raise Inconclusive(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e

def verify_service(P,raw,a,p,s,*,limits=None):
    if type(s)!=dict:raise Rejected("missing service")
    return check(P,raw,a,p,limits=limits,service=s)

def receive(P,raw,a,packet,base=None,*,limits=None):
    try:
        _over(_caps(P,limits)[1],"packet_bits",size(packet))
        p=S.apply_delta(base,packet) if "edit" in packet else packet
    except S.E.LIMITS as e:raise Limit(str(e)) from e
    except Exception as e:raise Rejected(str(e)) from e
    return check(P,raw,a,p,limits=limits)

def run(P,raw,*,limits=None):
    return _call(P,raw,limits,None)

class Session:
    def __init__(self,P):
        self.P=P;self.active=P.Session();self.previous=None
    def run(self,raw,*,limits=None):
        return _call(self.P,raw,limits,self)

def _call(P,raw,limits,session):
    t=v=tick();m=dict(forward=0,ns={})
    def mark(k):
        nonlocal v
        now=tick();m["ns"][k]=now-v;v=now
    stage="read"
    try:
        M,c=_caps(P,limits)
        M.check("bits",size(raw)); S.E.unpack(raw);mark("raw")
        stage="normalize"
        y,n,mp=S.derive(raw)
        mark("normalize")
        # Stage the next cache. Never commit a proof if the outer envelope fails.
        if session:
            temp=deepcopy(session.active)
        mark("stage_cache")
        stage="planner"
        z=(temp.run if session else P.run)(y,limits=limits)
        m["inner"]=z.pop("metrics");m["forward"]=m["inner"]["forward"]
        m["route"]=m["inner"].get("route");mark("planner")
        if "answer" in z:
            stage="restore"
            a=S._map(raw,y,mp,z["answer"],True)
            p=dict(format="SEM6/P",norm=n,inner=z["attachments"],answer=digest(a))
            mark("restore")
            stage="service"
            s=S.serve_raw(raw,a);mark("service")
            stage="verify"
            verify_service(P,raw,a,p,s,limits=limits);mark("cold")
            stage="packet"
            prior=session.previous if session else None
            packet=S.transmit(p,S.delta(prior,p) if prior else None)
            _over(c,"packet_bits",size(packet))
            if packet is not p:need(blob(S.apply_delta(prior,packet))==blob(p),"delta")
            b=m["bits"]=dict(input=size(raw),answer=size(a),proof=size(p),packet=size(packet),
                service=size(s),needs_base=packet is not p,front=size(n))
            b["total"]=sum(map(size,(raw,a,p,s)))
            b["transmitted"]=b["total"]-b["proof"]+b["packet"]
            mark("packet")
            z=dict(status=z["status"],answer=a,service=s,attachments=p,certificate=p)
            if session:
                z["packet"]=packet
                copy=deepcopy(p);m["retained_bits"]=temp.cache_bits()+footprint(copy)
                session.previous,session.active=copy,temp
                mark("cache")
    except Exception as ex:
        kind=("limit" if isinstance(ex,S.E.LIMITS) else "unsupported" if isinstance(ex,S.E.UNSUPPORTED)
              else "inconclusive" if isinstance(ex,S.E.MAYBE) else "invalid" if stage in ("read","service") else "rejected")
        z=dict(status=kind,stage=stage,reason=str(ex))
    mark("admin");m["total_ns"]=v-t;z["metrics"]=m
    return z
