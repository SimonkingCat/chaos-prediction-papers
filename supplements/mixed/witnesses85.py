"""Certify a mixed prefix protocol for every m=2,...,12. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[0] / "direction"))
try:
    from cap import BAD, margin
finally:
    sys.path.pop(0)

S = 10**12


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def support(vertices, radius):
    """Check each supporting plane, oriented by all remaining points."""
    hits, normals = 0, []
    for a, b, c in combinations(vertices, 3):
        n = cross(sub(b, a), sub(c, a))
        h = dot(a, n)
        sides = [dot(v, n) - h for v in vertices]
        if min(sides) < 0 < max(sides):
            continue
        # Also rejects collinear triples, coincident vertices and flat hulls.
        assert sides.count(0) == 3
        assert (max(sides) == 0 and h > 0) or (min(sides) == 0 and h < 0)
        # Require a strict relative margin greater than 10^-11.
        assert (h*S)**2 > (radius*(S+10))**2 * dot(n, n)
        normals.append(n if h > 0 else tuple(-x for x in n))
        hits += 1
    assert hits == 2*len(vertices) - 4
    return normals


def labels(m):
    return ([format(i, '04b') for i in range(m)] +
            [format(i, '05b') for i in range(2*m, 32)])


def check(m, record):
    assert type(m) is int and 2 <= m <= 12
    assert type(record['short']) is int and m == record['short']
    ell, targets, vectors = record['ell'], record['targets'], record['vectors']
    assert type(ell) is int and 0 < ell and 5*(ell+500)*64 < S
    assert len(targets) == 2 and all(type(x) is int and 0 < x < S for x in targets)
    assert targets[0] < targets[1]
    assert all(len(v) == 3 and all(type(x) is int for x in v) and
               0 < dot(v,v) <= S*S for v in vectors)
    codes = labels(m)
    assert len(codes) == len(vectors) == 32-m
    assert sum(2**(5-len(c)) for c in codes) == 32
    assert all(not a.startswith(b) and not b.startswith(a)
               for a, b in combinations(codes, 2))
    # Multiply every point v_i/target_i by the same denominator.
    radius = targets[0]*targets[1]
    vertices = [tuple(x*targets[5-len(c)] for x in v) for c, v in zip(codes, vectors)]
    normals = support(vertices, radius)
    count = len(normals)
    # An explicit separating axis for this fixed direction table alone.
    upper = [t + 800 for t in targets]

    def misses(n):
        for w, v in zip(codes, vectors):
            value = dot(n,v)
            if value > 0 and (S*value)**2 >= upper[len(w)-4]**2 * dot(n,n) * dot(v,v):
                return False
        return True

    assert any(misses(n) for n in normals), m
    for d, t in enumerate(targets, 4):
        lo, _ = margin(BAD, 8, Q(d*ell,S), Q(t,S))
        assert lo > Q(1,10**13), (m, d, lo)
        _, hi = margin(BAD, 8, Q(d*(ell+500),S), Q(upper[d-4],S))
        assert hi < -Q(1,10**13), (m, d, hi)
    print(f"{m:2d}  {32-2*m:2d}  0.{ell:012d}  0.{targets[0]:012d}  "
          f"0.{targets[1]:012d}  {count:2d}", flush=True)


def main():
    rows = json.loads((ROOT / "witnesses85.json").read_text(encoding="utf-8"))
    assert len(rows) == 11
    print("n4  n5  latency         c4              c5              facets", flush=True)
    for m, row in enumerate(rows, 2):
        check(m, row)
    print("PASS 11 prefix codes, all hulls and 44 worst-roll bounds")
    print("PASS each fixed direction table fails by latency + 5e-10")
    print("PASS relative support margin > 1e-11, final separation margin > 1e-13")


if __name__ == "__main__":
    main()
