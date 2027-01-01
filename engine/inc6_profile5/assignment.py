# Exact rectangular Hungarian routine from PIVOT/certificate.py, used on scaled signed integers.
def hungarian(C):
    r=len(C); n=len(C[0])
    if n<r: return None
    u=[0]*(r+1); v=[0]*(n+1); owner=[0]*(n+1)
    for start in range(1,r+1):
        owner[0]=start; j=0; dist=[float('inf')]*(n+1); parent=[0]*(n+1)
        used=set()
        while owner[j]:
            used.add(j); i=owner[j]
            for b,c in enumerate(C[i-1],1):
                if b in used: continue
                slack=c-u[i]-v[b]
                if slack<dist[b]: dist[b]=slack; parent[b]=j
            nxt=min((b for b in range(1,n+1) if b not in used),key=lambda b:dist[b])
            delta=dist[nxt]
            for b in range(n+1):
                if b in used: u[owner[b]]+=delta; v[b]-=delta
                else: dist[b]-=delta
            j=nxt
        while j:
            owner[j]=owner[parent[j]]; j=parent[j]
    return dict(perm=[owner.index(i,1)-1 for i in range(1,r+1)],left=u[1:],right=v[1:])

