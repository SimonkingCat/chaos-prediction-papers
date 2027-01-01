"""Three-axis obstruction and matching. Exact rational inequalities, Python >=3.10."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def bounds(a,b):
    k = 10**16
    r = isqrt(k*k*dot(a,a)*dot(b,b))
    return sorted((Q(k*dot(a,b),r),Q(k*dot(a,b),r+1)))


def test(p, threshold, radius):
    sign = [s for s in product((-1,1),repeat=3) if s[0]*s[1]*s[2]==1]
    basis = [tuple(v*int(j==i) for i in range(3)) for j in range(3) for v in (-1,1)]
    axes = [tuple(a*b for a,b in zip(s,x)) for s in sign for x in permutations(p)]
    axes.extend(tuple(-a for a in s) for s in sign)
    assert len(set(axes)) == len(axes) == 28
    assert max(bounds(a,b)[1] for a in axes for b in sign+basis) < threshold
    assert 1-(threshold-radius)**2 < Q('0.533')**2
    assert threshold+radius*Q('0.533') < Q('0.8486276')
    s = Q('0.92260219454')
    dots = {(i,j):bounds(axes[i],axes[j]) for i,j in combinations(range(28),2)}
    edges = {e for e,(l,h) in dots.items() if h >= 2*s*s-1}
    assert all(dots[e][0] >= 2*s*s-1 for e in edges)
    triples = []
    for i,j,k in combinations(range(28),3):
        if not {(i,j),(i,k),(j,k)} <= edges:
            continue
        assert i < j < 24 <= k
        square = 114+50*dots[i,j][1]+80*(dots[i,k][1]+dots[j,k][1])
        assert square < (18*s)**2, (i,j,k,square/324,float(s*s))
        triples.append((i,j,k))
    assert (len(edges),len(triples)) == (48,12)

    def match(rest):
        if not rest:
            return []
        i = min(rest)
        for j in sorted(rest-{i}):
            if (i,j) in edges:
                others = match(rest-{i,j})
                if others is not None:
                    return [(i,j)] + others
        return None

    pairs = match(set(range(28)))
    assert len(pairs)==14 and sorted(x for p in pairs for x in p)==list(range(28))
    assert all(dots[p][0] > 2*Q('0.93')**2-1 for p in pairs)
    print("PASS",p,"radius",radius,"48 pairs, 12 triple obstructions, exactly 14 caps")
    print("matching", pairs)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    test((84805,52029,10052),Q('0.84806'),Q('0.001'))
    test((84796500,52048138,10027208),Q('0.8479651'),Q('0.00124'))
