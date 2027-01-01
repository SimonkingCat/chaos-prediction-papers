"""Check common Walsh hits and the degree-three elimination tests (Python 3.10+)."""
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random


def basis(rows, start=None):
    """A row is encoded by its nonzero binary digits."""
    pivots = {} if start is None else start.copy()
    for v in rows:
        while v:
            key = v.bit_length()
            if key not in pivots:
                pivots[key] = v
                break
            v ^= pivots[key]
    return pivots


def support(f, size):
    """Set of Walsh frequencies of the sign (-1)^f. The truth table is a bitset."""
    return frozenset(p for p in range(size)
                     if sum((-1) ** (((f >> x) & 1) ^ ((p & x).bit_count() % 2))
                            for x in range(size)))


def applicable(family, spectra):
    if len(family) <= 4:
        return "short"
    if len(basis(family)) <= 3:
        return "rank"
    if len(family) != 5:
        return None
    total = reduce(xor, family)
    if not total:
        return "five"
    if total in family and all(spectra[total] & spectra[f] for f in family):
        return "four-plus-one"
    return None


def check_hits(family, spectra):
    # Start with one frequency hitting the first support. For the next
    # uncovered support, its hit can serve as the second basis vector.
    for p in spectra[family[0]]:
        need = [spectra[f] for f in family if p not in spectra[f]]
        if not need:
            return
        for q in need[0]:
            if all(q in s or (q ^ p) in s for s in need):
                return
    raise AssertionError(family)


def check_three():
    # By affine symmetry fix two common successes at 0 and 1.
    tables = [sum(1 << x for x in z) for z in combinations(range(2, 8), 4)]
    spectra = {f: support(f, 8) for f in tables}
    counts = Counter()
    for k in range(1, 6):
        for family in combinations(tables, k):
            tag = applicable(family, spectra)
            if tag:
                check_hits(family, spectra)
                counts[tag] += 1
    return counts


def check_four(rng):
    # Balance the five columns with four common successes. Each of four
    # triples of positives uses one distinct pair of negatives.
    counts = Counter()
    for n in range(512):
        rows = [31] * 4
        pairs = rng.sample(list(combinations(range(5), 2)), 4)
        for a, b in pairs:
            rows += [31 ^ (1 << a) ^ (1 << b), 1 << a, 1 << b]
        rng.shuffle(rows)
        family = tuple(sum(1 << i for i, row in enumerate(rows) if not (row >> j & 1))
                       for j in range(5))
        assert all(f.bit_count() == 8 for f in family)
        assert reduce(xor, family) == 0
        spectra = {f: support(f, 16) for f in family}
        check_hits(family, spectra)
        counts["five" if len(set(family)) == 5 else "duplicated"] += 1
    return counts


MONOMIALS = [s for s in range(512) if s.bit_count() <= 3]
ROWS = [sum(1 << i for i, s in enumerate(MONOMIALS) if x & s == s)
        for x in range(512)]


def screen(points):
    """Rank and one minimum-increment point. A small increment certifies linearity."""
    pivots = basis(ROWS[x] for x in points)
    r = len(pivots)
    def added(x):
        extras = (ROWS[x] ^ ROWS[x ^ (1 << i)] for i in range(9))
        return len(basis(extras, pivots)) - r
    return r, min((added(x), x) for x in range(512))


def check_slice():
    """Integer constraints from shift counts and the three-sign decomposition."""
    def sizes(bound, difference):
        return [(t, p) for t in range(1, bound) for p in (1 << i for i in range(9))
                if t % p == 0 and 2*t*(256-t) == difference*(256-p)]
    assert sizes(96, 128) == [(64, 64)]
    assert sizes(48, 64) == [(32, 32)]
    assert [(m, b) for m in range(105, 129) for b in (0, 8, 16)
            if 128 == m + 16 + b] == [(112, 0)]
    assert 128 == 104 + 16 + 8


def check_nine(rng):
    assert len(MONOMIALS) == len(basis(ROWS)) == 130
    assert screen(range(128)) == (64, (2, 0))
    # Two 4-flats intersecting in a 3-flat meet the 24-point lower bound.
    b, c = set(range(16)), set(range(8)) | set(range(16, 24))
    assert all(reduce(xor, (ROWS[x] for x in z)) == 0 for z in (b, c, b ^ c))
    assert len(b | c) == 24
    census = Counter()
    for _ in range(40):
        rank, (increment, _) = screen(rng.sample(range(512), 128))
        census[rank, increment] += 1
        assert increment <= 130 - rank
    return dict(sorted(census.items()))


if __name__ == "__main__":
    check_slice()
    print("n=3, applicable families:", dict(check_three()))
    print("n=4, sampled products:", dict(check_four(Random(914))))
    print("n=9, sampled (rank, minimum increment):", check_nine(Random(919)))
