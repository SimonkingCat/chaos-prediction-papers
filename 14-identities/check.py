"""Exhaustive first-step transcript diameters in integer numerator units."""
from functools import lru_cache
from itertools import combinations, permutations
from fractions import Fraction

def check(a,b,L):
    N=len(a)
    M=sum(b)
    assert L>N and min(x+(L-N)*y for x,y in zip(a,b))>M
    D=sum(a)+2*L*M
    assert D>0
    def score(i,k):
        return a[i]+(L-N+k)*b[i]
    def response(v):
        z=(v>>N).bit_count()
        return sum((a[i]+z*b[i])*((v>>i)&1) for i in range(N))
    ballots=range(1<<(L+N))
    f=list(map(response,ballots))
    assert 0<=min(f)<=max(f)<=D
    layers=[tuple(x for x in ballots if x.bit_count()==t) for t in range(N+L+1)]
    @lru_cache(None)
    def width(states,k):
        span=max(map(f.__getitem__,states))-min(map(f.__getitem__,states))
        if not k or not span:
            return span
        for i in range(L+N):
            left=tuple(v for v in states if not v>>i&1)
            if left and len(left)<len(states):
                right=tuple(v for v in states if v>>i&1)
                span=min(span,max(width(left,k-1),width(right,k-1)))
        return span
    opts=[]
    for k in range(N+1):
        best=sum(sorted(score(i,k) for i in range(N))[:N-k])
        assert best==max(width(states,k) for states in layers)
        good=set()
        for S in combinations(range(N+L),k):
            mask=sum(1<<i for i in S)
            hist={}
            for v in ballots:
                hist.setdefault((v.bit_count(),v&mask),[]).append(f[v])
            actual=max(max(row)-min(row) for row in hist.values())
            assert actual>=best
            if all(i<N for i in S):
                assert actual==sum(score(i,k) for i in range(N) if i not in S)
            else:
                assert actual>best
            if actual==best:
                good.add(frozenset(S))
        opts.append(good)
    bounds=[]
    for i in range(N):
        higher=lambda k: sum(score(j,k)>score(i,k) for j in range(N))
        atleast=lambda k: sum(score(j,k)>=score(i,k) for j in range(N))
        bounds.append((1+max(k for k in range(N+1) if k<=higher(k)),
                       min(k for k in range(N+1) if k>=atleast(k))))
    for perm in permutations(range(N)):
        ok=all(frozenset(perm[:k]) in opts[k] for k in range(N+1))
        assert ok==all(bounds[i][0]<=j<=bounds[i][1] for j,i in enumerate(perm,1))
    print("Passed",a,b,L)
if __name__=="__main__":
    check([9,0,0],[0,2,2],6)
    check([8,8,7],[0,0,1],4)
    check([4,5,5],[1,0,0],5)
    check([11,9,8,7],[0,1,2,1],5)
    check([1,1],[0,0],3)
    assert Fraction(416-408,3264)==Fraction(1,408)
