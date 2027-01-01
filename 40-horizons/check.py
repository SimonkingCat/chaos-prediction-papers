"""Exact finite inequalities for the heterogeneous five-vote examples."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm

n=lambda x:x.bit_count()
h=lambda x:n(x&7)
p=[Q(x,162) for x in [27,55,107,135]]
a,b=Q(16,405),Q(19,405)
states=range(32)
pairs=[(x,y) for x,y in combinations(states,2) if n(x)==n(y)]
tol=Q(2,5)

def envelope():
    B=lambda u,z:sum(v*comb(3,j)*z**j*(1-z)**(3-j) for j,v in enumerate(u))
    u=[z+b for z in p]
    integer_rows=[[342,464,698,813],[434,521,688,767],[500,561,680,736],
                  [546,590,674,714],[579,611,670,698]]
    for step,row in enumerate(integer_rows,2):
        v=[Q(i,1000) for i in row]
        assert all(B(u,z+b)<=v[i] for i,z in enumerate(p))
        assert v==sorted(v)
        assert max(v[i]+v[j] for i in range(4) for j in range(4) if i+j<=4)<=1+tol
        assert B(u,Q(497,810))+B(u,Q(637,810))<=1+tol
        u=v
    assert 2*u[3]-1<tol
    inward=[z+b if i<2 else z-b for i,z in enumerate(p)]
    assert max(abs(inward[h(x)]-inward[h(y)]) for x,y in pairs)==tol
    assert p[2]-p[1]+2*a==tol and p[2]-p[0]-2*b==tol
    print("Endpoint envelopes and both rational thresholds passed.")

def example(radius,exceptions,expected):
    prob=[p[h(x)]+(radius if n(x)>=2 and x not in exceptions else -radius)
          for x in states]
    denom=lcm(*(z.denominator for z in prob))
    numer=[int(denom*z) for z in prob]
    W=[[u**n(y)*(denom-u)**(5-n(y)) for y in states] for u in numer]
    assert all(sum(r)==denom**5 and min(r)>0 for r in W)
    obs=numer
    d=denom
    edges={}
    t=1
    while 5*(max(obs)-min(obs))>2*d:
        for x,y in pairs:
            if 5*abs(obs[x]-obs[y])>2*d:
                edges.setdefault(x^y,t)
        if radius==Q(14885,10**5):
            diff=Q(abs(obs[17]-obs[18]),2*d)
            if t<=3:
                assert diff<=Q(1,5)
            if t==4:
                assert Q(20000231,10**8)<diff<Q(20000232,10**8)
        obs=[sum(v*w for v,w in zip(obs,row)) for row in W]
        d*=denom**5
        t+=1
        assert t<100
    minimal={e for e in edges if not any(m!=e and (m&e)==m for m in edges)}
    stop=max((edges[z] for z in minimal),default=0)
    good=lambda S,k:all(S&e for e in edges if edges[e]<=k)
    assert all(good(S,stop)==good(S,t) for S in states)
    assert not stop or any(good(S,stop-1)!=good(S,t) for S in states)
    eligible=[S for S in states if good(S,t)]
    best=min(map(n,eligible))
    opt=[S for S in eligible if n(S)==best]
    assert sorted(opt)==sorted(expected)
    print("radius",radius,"shortest window",stop,"first globally safe column",t,
          "optimal masks",opt)
    if radius==Q(14885,10**5):
        assert good(24,3) and not good(24,4)
    return stop

if __name__=="__main__":
    envelope()
    example(Q(14885,10**5),[18],[18])
    example(Q(15027,10**5),[18,12],[19,13])
    example(Q(15316,10**5),[18,12,9,17],[31-(1<<j) for j in range(5)])
