from snapshot import *
def reverse():
    masks=[{} for _ in ACT]
    for a,d in zip(ACT,masks):
        for x,y in enumerate(F):
            d[y|a]=d.get(y|a,0)|(1<<x)
    pre=[list(d.items()) for d in masks]
    out={}
    q=[(0,-1,1<<511,())]
    while q:
        v,_,S,w=heappop(q)
        if any(S&X==S for X in out):continue
        out[S]=(v,w)
        for i,L in enumerate(pre):
            P=sum(b for y,b in L if S>>y&1)
            if P and P&~S:
                heappush(q,(v+PRICES[i],-P.bit_count(),P,(i,)+w))
    return out
