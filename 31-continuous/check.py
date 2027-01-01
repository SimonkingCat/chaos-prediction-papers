"""Integer certificates for the continuous-offset article. No packages needed."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import ceil, isqrt
from pathlib import Path
HERE = Path(__file__).resolve().parent
D = 10**50
ERR = sum(4**k for k in range(14))

def orbit(u, z, u_scale=10**14, z_scale=10**18):
    """Every returned coordinate approximates D times the target within ERR."""
    assert abs(u) <= u_scale and abs(z) <= z_scale
    assert D % u_scale == D % z_scale == 0
    t = z * (D // z_scale)
    y = []
    for j in range(8):
        y.append(u * (D // u_scale) + t)
        if j < 7:
            for _ in range(2):
                t = 2 * t * t // D - D
    return tuple(y)


def possible_predecessors(points, width):
    # Keep every possible same-row pair, with the lower index in the bit mask.
    n = len(points)
    pred = [(1 << i) - 1 for i in range(n)]
    cap = width + 2 * ERR
    for column in zip(*points):
        order = sorted(range(n), key=column.__getitem__)
        sorted_col = [column[i] for i in order]
        prefix = [0]
        for i in order:
            prefix.append(prefix[-1] | (1 << i))
        for i, y in enumerate(column):
            lo = bisect_left(sorted_col, y - cap)
            hi = bisect_right(sorted_col, y + cap)
            pred[i] &= prefix[hi] ^ prefix[lo]
    return pred


def bits(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask -= first


def blocks(graph):
    remaining = (1 << len(graph)) - 1
    while remaining:
        q = remaining & -remaining
        block = 0
        while q:
            bit = q & -q
            remaining ^= bit
            block |= bit
            q = (q ^ bit) | (remaining & graph[bit.bit_length() - 1])
        yield block


def max_weight(mask, graph, weights):
    best = 0
    while mask:
        bit = mask & -mask
        mask -= bit
        i = bit.bit_length() - 1
        best = max(best, weights[i] + max_weight(mask & graph[i], graph, weights))
    return best



def lower():
    data = [tuple(map(int, s.split())) for s in (HERE/"points.txt").read_text().splitlines()]
    assert len(data) == len(set((u, z) for u, z, w in data)) == 3431
    weights = [w for u, z, w in data]
    assert min(weights) > 0
    width = 2*5000462524*(D//10**10)
    pred = possible_predecessors([orbit(u, z) for u, z, w in data], width)
    graph = pred.copy()
    for i, mask in enumerate(pred):
        for j in bits(mask):
            graph[j] |= 1 << i
    ratios = [Fraction(sum(weights[i] for i in bits(group)), max_weight(group, graph, weights))
              for group in blocks(graph)]
    total = sum(map(ceil, ratios))
    print("weighted graph, components", len(ratios), "required rows", total)
    assert total >= 2959

    groups = (HERE/"chain.txt").read_text().strip().split("\n\n")
    sizes = [len(s.splitlines()) for s in groups]
    values = [orbit(*map(int, s.split())) for g in groups for s in g.splitlines()]
    assert len(values) == 4724 and sizes[0] == 4069 and len(sizes) == 29
    pred = possible_predecessors(values, 2*457592778995*(D//10**12))
    start = sizes[0]
    anchors = (1 << start)-1
    assert not any(pred[:start])
    for n in sizes[1:]:
        assert not any(p & (((1 << start)-1) ^ anchors) for p in pred[start:start+n])
        assigned = {}
        for i in range(start, start+n):
            mask = pred[i] & anchors
            for j, choice in assigned.items():
                if not (pred[i] >> j) & 1:
                    mask &= ~choice
            if not mask:
                break
            assert not mask & (mask-1)
            assigned[i] = mask
        else:
            raise AssertionError("failed forced group")
        start += n
    print("anchor groups", sizes[0], len(sizes)-1, "required rows", sizes[0]+len(sizes)-1)


FIVE = ((-245, -232, -450), (-109, -122, -340), (1, 14, -204),
        (137, 124, -94), (247, 260, 42))


def edges(state):
    up, t = state
    w = 13500000 * (t + 300)
    if up:
        d = isqrt(w)
        a = isqrt((90001-d)//2 - 1) + 1
        b = isqrt((90000+d)//2)
        assert d*d <= w and 90000-d <= 2*a*a and 2*b*b <= 90000+d
        return [((False, a), 0, a), ((True, b), 300, 300-b),
                ((False, -b), -300, 300-b)]
    d = isqrt(w-1) + 1
    a = isqrt((90000-d)//2)
    b = isqrt((90001+d)//2 - 1) + 1
    assert d*d >= w and 90000-d >= 2*a*a and 2*b*b >= 90000+d
    m = (a+b)//2
    return [((True, a), m, b-m), ((False, -a), -m, b-m)]


def walk(n, state, suffix):
    if not n:
        yield suffix
    else:
        for child, a, b in edges(state):
            assert 0 <= b <= 100
            yield from walk(n-1, child, ((a, b),) + suffix)


def inherited(n, low, suffix):
    # The two older six-bin blocks use only the R40 "lo" and "any" states.
    if not n:
        yield suffix
    else:
        choices = [(False, 190), (True, -190)] if low else [
            (False, 200), (True, -200), (True, 0)]
        for child, a in choices:
            yield from inherited(n-1, child, ((a, 100),) + suffix)


def mode(path):
    a, b = sorted((v for _, v in path), reverse=True)[:2]
    if a <= 75:
        return 75
    if a <= 90:
        return 90
    if a <= 95 and b <= 82:
        return 95
    return 100


def variants(q, sign):
    if q == 95:
        for a, b, c in FIVE:
            yield sign*a, sign*b, sign*c
    else:
        h = 150-q
        for k in range(-300+h, 300, 2*h):
            yield k, k, k+sign*(q-300)


def dictionary(verbose=False):
    blocks = [
        ("low", 1, walk(7, (False, -100), ())),
        ("middle", 0, inherited(7, True, ())),
        ("high-left", -1, walk(6, (False, -285), ((-300, 15),))),
        ("high-right", -1, walk(6, (True, 285), ((300, 15),))),
        ("high-center", -1, inherited(6, True, ((0, 100),))),
    ]
    for name, sign, patterns in blocks:
        counts, rows = Counter(), 0
        for path in patterns:
            q = mode(path)
            counts[q] += 1
            for a, b, c in variants(q, sign):
                rows += 1
                yield tuple(m+(a if r > 82 else b) for m, r in path)+(c,)
        if verbose:
            print(name, "q=75/90/95/100", [counts[q] for q in (75, 90, 95, 100)],
                  "rows", rows)



def representatives(a, b, cuts):
    seq = sorted({a, b} | {v for v in cuts if a < v < b})
    yield from seq
    for x, y in zip(seq, seq[1:]):
        yield (x+y)//2  # inputs doubled, cuts even


def shifts():
    # U, k, X, T in these tests are doubled. For U strictly between
    # consecutive integer events, all orderings of endpoints persist.
    for k in range(-500, 501, 200):
        for u in range(k-100, k+101):
            for q in (75, 90, 100):
                assert any(abs(k-2*a) <= 2*q and abs(u-2*a) <= 300-2*q
                           for a, b, c in variants(q, 1))
            use = [(2*a, 2*c) for a, b, c in FIVE if abs(u-2*b) <= 136]
            for t in representatives(u-600, max(u, k)-300, [c+i for a,c in use for i in (-300,300)]):
                intervals = sorted((a-300, a+300) for a,c in use if abs(t-c) <= 300)
                end = u-190
                for x, y in intervals:
                    if x <= end:
                        end = max(end, y)
                assert end >= u+190, (k, u, t)
    def p(x):
        x = Fraction(x, 300)
        return 300*(8*x**4-8*x**2+1)
    assert min(p(90), p(290)) > 100 and max(p(100), p(285)) < 100 and p(290) > 150
    print("grid coverage PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lower()
    shifts()
    rows = list(dictionary(True))
    assert len(rows) == len(set(rows)) == 7337
    print("continuous upper bound", len(rows))
