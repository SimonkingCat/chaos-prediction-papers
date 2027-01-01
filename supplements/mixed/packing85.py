"""A finite obstruction independent of the small directions or the triangulation."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def unit_dot_upper(x, y):
    # Rational enclosure of normalized dot products, including negative ones.
    f = 10**14
    d = dot(x, y)
    root = isqrt(dot(x, x)*dot(y, y)*f*f)
    return Q(d*f, root + (d < 0))


def main():
    s, l = Q("0.92260219454"), Q("0.8486276")
    limit = Q("0.84806")
    signs = [t for t in product((-1, 1), repeat=3) if t[0]*t[1]*t[2] == 1]
    large = signs + list(sorted(set(permutations((1, 0, 0))) |
                                set(permutations((-1, 0, 0)))))
    sample = [tuple(x*y for x, y in zip(t, p)) for t in signs
              for p in permutations((84805, 52029, 10052))]
    sample += [tuple(-x for x in t) for t in signs]
    assert len(large) == 10 and len(set(sample)) == len(sample) == 28
    assert max(unit_dot_upper(p, t) for p in sample for t in large) < limit
    # For dot < limit-0.001 the elementary chord bound suffices.
    # Otherwise the perpendicular component is strictly less than 0.532.
    assert 1-(limit-Q("0.001"))**2 < Q("0.532")**2
    assert limit + Q("0.001")*Q("0.532") < l
    print("PASS 10 large caps miss 28 axes under independent chord shifts <= 0.001")
    dots = {(i, j): unit_dot_upper(sample[i], sample[j])
            for i, j in combinations(range(28), 2)}
    pairs = {e for e, d in dots.items() if d >= 2*s*s-1}
    hard = 0
    for i, j, k in combinations(range(28), 3):
        if not all(e in pairs for e in ((i, j), (i, k), (j, k))):
            continue
        hard += 1
        assert i < j < 24 <= k
        # A convex combination has norm smaller than s.
        square = 25+25+64+50*dots[i, j]+80*dots[i, k]+80*dots[j, k]
        assert square < (18*s)**2
    assert hard == 12 and len(pairs) == 48
    print("PASS 3276 triples, 12 use weights 5, 5, 8, every small cap hits at most 2")
    assert 12*2 < 28
    print("PASS even 13 small caps are insufficient here")


if __name__ == "__main__":
    main()
