"""Price ordered distinct paths per effect, retaining multiplicity up to h."""
from .hz_common import ordkey, Q, Z
from collections import defaultdict

def shortlist(d,s,t,h,mon):
    from .compile_paths import flood,arc_key,mix,NIL
    A=defaultdict(set); B=defaultdict(set); G=defaultdict(list)
    for e in d['arcs']:
        x,y=e['src'],e['dst']
        if x!=t and y!=s:
            A[x].add(y); B[y].add(x)
            G[x].append((y,e['id'],Q(e['cost']),arc_key(e)))
    W=flood(s,A)&flood(t,B)
    if t not in W: return []
    block={x:flood(x,A)&flood(x,B) for x in W}
    rank={x:len((flood(x,B)&W)-block[x]) for x in W}
    buckets=[defaultdict(list) for _ in range(len(W)+1)]
    buckets[1][s,frozenset([s]),NIL]=[(Q(0),())]
    done=defaultdict(list)
    for part in buckets:
        for (x,seen,k),best in part.items():
            if x==t:
                done[k].extend(best)
                continue
            for y,name,c,r in G[x]:
                mon.pay(len(best))
                if y not in W or y in seen or k[0]&r[0]: continue
                u=(seen&block[y])|{y}
                tab=buckets[rank[y]+len(u)][y,u,mix(k,r)]
                tab.extend((p+c,a+(name,)) for p,a in best)
                tab.sort()
                del tab[h:]
        part.clear()
    return [(k,c,a) for k in sorted(done,key=ordkey) for c,a in sorted(done[k])[:h]]

def menu(P,h,mon):
    if P.clones: return [shortlist(P.d,s,t,h,mon) for s,t in P.d['demands']]
    return [[(k,L[k][2],L[k][3]) for k in sorted(L,key=ordkey)] for L in P.L]
