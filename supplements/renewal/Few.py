"""Exact recovery and optimal depth for m <= b+2, b <= 4 independent-bit queries."""
from functools import reduce
from operator import xor
from itertools import combinations, product


def _sum(xs):
    return reduce(xor,xs,0)


def _take(x,k):
    r=0
    for _ in range(min(k,x.bit_count())):
        r|=x&-x
        x&=x-1
    return r


def median(centers, radii):
    a,b,c=centers
    h=(a&b)|(b&c)|(a&c)
    for x,r in zip(centers,radii):
        if (x^h).bit_count()>r:
            h^=_take(x^h,(x^h).bit_count()-r)
            break
    if all((x^h).bit_count()<=r for x,r in zip(centers,radii)):
        return h
    return None


def _basis(vs):
    basis={}
    for x in vs:
        while x:
            j=x.bit_length()
            if j not in basis:
                basis[j]=x
                break
            x^=basis[j]
    return list(basis.values())


def _solve(s,d,b):
    hard=[i for i,x in enumerate(s) if x.bit_count()>d[i]]
    m=len(hard)
    if m>b+2 or b>4 and m>b+1:
        raise ValueError("outside proven range for the number of hard requests")
    groups={j:[i for l,i in enumerate(hard) if j>>l&1] for j in range(1<<m)}
    center={j:_sum(s[i] for i in g) for j,g in groups.items()}
    radius={j:sum(d[i] for i in g) for j,g in groups.items()}
    rel=[j for j in groups if j and center[j].bit_count()<=radius[j]]
    v=[x if i in hard else 0 for i,x in enumerate(s)]
    block=[]
    h=0
    if m==b+1:
        if not rel:
            return None
        block=[rel[0]]
    if m==b+2:
        tri=next(((a,c) for a,c in combinations(rel,2) if a^c in rel),None)
        if tri is None:
            return None
        a,c=tri
        block=[a&~c,c&~a,a&c]
        h=median([center[j] for j in block],[radius[j] for j in block])
        assert h is not None
    for j in block:
        diff=center[j]^h
        for i in groups[j]:
            e=_take(diff,d[i])
            diff^=e
            v[i]^=e
        assert not diff
    stored=_basis(v)
    assert len(stored)<=b
    coeff={_sum(y for i,y in enumerate(stored) if j>>i&1):j
           for j in range(1<<len(stored))}
    reads=[x^y for x,y in zip(s,v)]
    assert all(x.bit_count()<=k for x,k in zip(reads,d))
    return dict(basis=stored,combine=[coeff[x] for x in v],read_masks=reads)


def solve(masks,bits=2,budgets=None):
    """Find the smallest common budget, or decide a supplied list of budgets."""
    if (not isinstance(masks,(tuple,list)) or not masks or
            any(type(x) is not int or x<0 for x in masks) or
            type(bits) is not int or not 0<=bits<=4):
        raise ValueError("expected nonnegative masks and 0..4 bits")
    if budgets is not None:
        if (not isinstance(budgets,(tuple,list)) or len(masks)!=len(budgets)
                or any(type(x) is not int or x<0 for x in budgets)):
            raise ValueError("one nonnegative budget per request")
        row=_solve(masks,budgets,bits)
        return dict(feasible=row is not None,witness=row)
    if len(masks)>bits+2:
        raise ValueError("for optimal depth, use at most bits+2 masks")
    lo,hi=-1,max(x.bit_count() for x in masks)
    while hi-lo>1:
        d=(hi+lo)//2
        if _solve(masks,[d]*len(masks),bits) is None:
            lo=d
        else:
            hi=d
    return dict(depth=hi,witness=_solve(masks,[hi]*len(masks),bits))


def _subspaces(n,b):
    levels={(0,)}
    for _ in range(b):
        levels={tuple(sorted(h+tuple(x^y for y in h))) for h in levels
                for x in range(1,1<<n) if x not in h}
    return levels


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    from random import Random
    rng=Random(89)
    cases=0
    for b in range(5):
        n=max(5,b+1)
        spaces=_subspaces(n,b)
        for _ in range(100):
            rows=[rng.randrange(1<<n) for _ in range(b+2)]
            d=[rng.randrange(3) for _ in rows]
            distances=[tuple(min((v^x).bit_count() for x in h) for v in rows)
                       for h in spaces]
            assert solve(rows,b,d)["feasible"]==any(
                all(i<=j for i,j in zip(ds,d)) for ds in distances)
            r=solve(rows,b)
            assert r["depth"]==min(map(max,distances))
            data=r["witness"]
            for s,mask,c in zip(rows,data["read_masks"],data["combine"]):
                v=_sum(x for i,x in enumerate(data["basis"]) if c>>i&1)
                assert mask^v==s and mask.bit_count()<=r["depth"]
            cases+=1
    print("PASS",cases,"mask families vs all linear spaces at common and unequal budgets")
    checks=0
    for y,z in product(range(16),repeat=2):
        c=(0,y,z)
        for d in product(range(5),repeat=3):
            ok=all((c[i]^c[j]).bit_count()<=d[i]+d[j] for i,j in combinations(range(3),2))
            assert (median(c,d) is not None)==ok
            checks+=1
    print("PASS",checks,"median intersections in dimension four")


if __name__=="__main__":
    main()
