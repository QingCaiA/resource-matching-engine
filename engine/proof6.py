"""Bounded decoder and fixed derivation proof languages."""
import json,zlib,base64
from core5.uc_contract import blob,need,fields
from core5.protocol import Limit,DEFAULT
from core5.wire import delta,apply_delta,bits

def split(limits):
    if limits is None:limits={}
    need(type(limits)==dict and all(type(v)==int and v>=0 for v in limits.values()),'limits')
    b=limits.get('bits',DEFAULT['bits'])
    c={k:limits.get(k,v) for k,v in dict(plan_steps=10**9,proof_bits=b,packet_bits=b).items()}
    return {k:v for k,v in limits.items() if k not in c},c

def before(cap,key,minimum):
    if cap<minimum:raise Limit('%s minimum %d > %d'%(key,minimum,cap))

def policy(route,front,caps,tree):
    z='0'*64
    low=dict(format='P6',input=z,answer=z,route=route)
    return dict(route=route,lower=bits(low),plain_lower=bits(dict(low,front=front,tree=tree)),
        languages=['ordered','live'] if route=='binary' else ['native'],
        transport=['plain','deflate'],caps=caps,objective='packet,proof,grammar')

def pack(p):
    body=blob([p['format'],p['front'],p['tree'],p['proof']])
    data=base64.b64encode(zlib.compress(body,3)).decode('ascii')
    return dict(format='Z6',route=p['route'],input=p['input'],answer=p['answer'],data=data)

def unpack(p):
    if p.get('format')!='Z6':return p
    fields(p,'format input answer route data')
    raw=base64.b64decode(p['data'],validate=True)
    obj=zlib.decompressobj()
    body=obj.decompress(raw,16000001)
    if len(body)>16000000:raise Limit('expanded certificate')
    need(obj.eof and not obj.unused_data and not obj.unconsumed_tail,'damaged stream')
    need(base64.b64encode(raw).decode('ascii')==p['data'],'noncanonical string')
    f,front,tree,core=json.loads(body)
    need(f in ('DEFAULT5','P6') and body==blob([f,front,tree,core]),'inner format')
    return dict(format=f,input=p['input'],answer=p['answer'],route=p['route'],front=front,tree=tree,proof=core)

def options(p):
    yield 'ordered' if p['route']=='binary' else 'native',p
    if p['route']=='binary':
        q=p['proof']
        live=[e[1:] for e in q['obligations'] if e[1]!='mass']
        yield 'live',dict(p,format='P6',proof=dict(format='LIVE6',arity=q['arity'],obligations=live))

def virtual(base):
    """A canonical set of permitted encodings for the preceding derivation."""
    if base is None:return []
    previous=unpack(base)
    if previous.get('route')=='binary' and previous.get('format')=='DEFAULT5':
        previous=list(options(previous))[-1][1]
    out=[previous]
    if bits(previous)<=128000000:out.append(pack(previous))
    return out

def reconstruct(packet,base=None):
    if 'edit' not in packet:return packet
    from core5.wire import digest
    for old in virtual(base):
        if digest(old)==packet.get('base'):return apply_delta(old,packet)
    raise ValueError('wrong canonical base')

def select(p,cap,base,m):
    best=None
    bases=virtual(base)
    m['virtual_base_bits']=[bits(x) for x in bases]
    log=m['wire_options']=[]
    for lang,r in options(p):
        for enc in ['plain','deflate']:
            if enc!='plain' and bits(r)>128000000:continue
            full=r if enc=='plain' else pack(r)
            b=bits(full)
            patches=[delta(x,full) for x in bases]
            patch=min(patches,key=bits,default=None)
            pb=bits(patch) if patch is not None else None
            use=pb is not None and pb<b
            nb=pb if use else b
            ok=b<=cap['proof_bits'] and nb<=cap['packet_bits']
            log.append(dict(language=lang,encoding=enc,proof=b,patch=pb,packet=nb,admitted=ok,
                            alternatives=list(map(bits,patches))))
            if ok and (best is None or (nb,b)<best[:2]):
                best=(nb,b,len(log)-1,full,patch if use else full)
    if best is None:raise Limit('proof_bits/packet_bits: no admissible delivery for selected derivation')
    _,_,i,full,packet=best
    m['delivery']=dict(log[i],index=i)
    if packet is not full:need(blob(reconstruct(packet,base))==blob(full),'local reconstruction')
    return full,packet
