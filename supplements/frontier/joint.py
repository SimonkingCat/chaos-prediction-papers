"""Exact minimum rescue cost with serial communication, R84 (Python 3.10+)."""
from fractions import Fraction as Q
from functools import cache
from math import inf
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "decision"))
try:
    from cuts import (START, V, wait, sites, apply, from_bits, PRICES, reverse,
                      verify_catalog, common, minimal)
finally:
    sys.path.pop(0)

MODES = ("fixed", "prefix", "probe")
H = len(START) - 1
FULL = (1 << len(START)) - 1
LABEL = sorted({V[x] for x in START})
CLASSES = [sum(1 << i for i, x in enumerate(START) if V[x] == v) for v in LABEL]
TESTS = [sum(1 << i for i, x in enumerate(START) if x >> j & 1) for j in range(7)]
CAT = reverse()
PRICES_ALL = sorted({p for p, _ in CAT.values()})
assert wait(START, 13) == wait(START, 15)


@cache
def table(t):
    after = wait(START, t)
    return sorted((c, w, sum(1 << i for i, x in enumerate(after) if m >> x & 1))
                  for m, (c, w) in CAT.items())


@cache
def action(g, t):
    return next(((c, w) for c, w, m in table(t) if g & m == g), (inf, ()))


def subsets(g):
    a = g
    while a:
        yield a
        a = (a - 1) & g


def plan(times, mode, budget):
    def ok(g, d):
        return action(g, times[d])[0] <= budget

    if mode == "probe":
        @cache
        def tree(g, d):
            if any(g & c == g for c in CLASSES) and ok(g, d):
                return (("", g, ()),)
            for j, s in enumerate(TESTS, 1):
                if g & s and g & ~s:
                    left = tree(g & ~s, d + 1)
                    if left is None:
                        continue
                    right = tree(g & s, d + 1)
                    if right is not None:
                        return tuple((digit + b, a, (j,) + q)
                                     for digit, child in zip("01", (left, right))
                                     for b, a, q in child)
            return None
        return tree(FULL, 0)

    def allocate(depth):
        @cache
        def leaf(g):
            if depth is not None:
                return depth if ok(g, depth) else -1
            return next((d for d in range(H, -1, -1) if ok(g, d)), -1)

        @cache
        def cover(g):
            if not g:
                return 0, ()
            best = (inf, ())
            for a in subsets(g):
                if not (a & (g & -g)):
                    continue
                d = leaf(a)
                if d >= 0:
                    cost, rest = cover(g ^ a)
                    best = min(best, (cost + (1 << (H-d)), ((d, a),) + rest))
            return best

        pieces = [cover(c) for c in CLASSES]
        if sum(k for k, _ in pieces) > (1 << H):
            return None
        codes = []
        last = code = 0
        for d, g in sorted(v for _, leaves in pieces for v in leaves):
            code <<= d - last
            codes.append((format(code, f"0{d}b") if d else "", g, ()))
            code += 1
            last = d
        if depth is None:
            # Suppress unary trie nodes. A shorter code can always wait.
            def shorten(rows, k):
                if len(rows) == 1:
                    return (("", rows[0][1], ()),)
                kids = [[r for r in rows if r[0][k] == c] for c in "01"]
                if not all(kids):
                    return shorten(rows, k + 1)
                return tuple((c + b, a, q) for c, sub in zip("01", kids)
                             for b, a, q in shorten(sub, k + 1))
            return shorten(codes, 0)
        return tuple(codes)

    if mode == "prefix":
        return allocate(None)
    for depth in range((len(LABEL)-1).bit_length(), H.bit_length() + 1):
        ans = allocate(depth)
        if ans is not None:
            return ans
    return None


def ticks(h, ell):
    return tuple(min(13, int(h + d*ell)) for d in range(H + 1))


def first(n, predicate):
    lo, hi = -1, n
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def solve(mode, latency, start=0):
    if mode not in MODES:
        raise ValueError("mode must be fixed, prefix or probe")
    if any(type(v) not in (int, str, Q) for v in (start, latency)):
        raise ValueError("use integer or rational string times")
    try:
        h, ell = Q(start), Q(latency)
    except ZeroDivisionError as err:
        raise ValueError("zero denominator") from err
    if min(h, ell) < 0:
        raise ValueError("nonnegative times required")
    data = dict(round=84, mode=mode, start=str(h), latency=str(ell), cost=None, leaves=[])
    ts = ticks(h, ell)
    k = first(len(PRICES_ALL), lambda i: plan(ts, mode, PRICES_ALL[i]) is not None)
    if k == len(PRICES_ALL):
        return data
    data["cost"] = b = PRICES_ALL[k]
    witness = plan(ts, mode, b)
    if mode == "fixed":
        assert len({len(s) for s, _, _ in witness}) == 1
    seen, paths = 0, {}
    for code, g, probes in witness:
        assert g and not g & seen
        assert sum(s.startswith(code) for s, _, _ in witness) == 1
        seen |= g
        if mode == "probe":
            assert len(probes) == len(code)
            for d, j in enumerate(probes):
                assert paths.setdefault(code[:d], j) == j
                assert all(str(x >> (j-1) & 1) == code[d] for x in from_bits(g))
        t = int(h + ell * len(code))
        r = t if t < 13 else 13 + (t-13) % 2
        price, w = action(g, r)
        states = from_bits(g)
        quote, = {V[x] for x in states}
        assert price == sum(PRICES[a] for a in w) <= b
        assert all(apply(x, w) == 511 for x in wait(states, r))
        data["leaves"].append(dict(code=code, probes=probes, ticks=t, quote=quote,
                                   inactive=[sites(511 ^ x) for x in states],
                                   charge=price, actions=w))
    assert seen == FULL and max(r["charge"] for r in data["leaves"]) == b
    return data


@cache
def breakpoints(h):
    return sorted({Q(0)} | {(t-h)/d for t in range(1, 14) if t > h
                             for d in range(1, H+1)})


def cutoff(mode, budget, h=Q(0)):
    """First failing latency. None denotes feasibility for all latencies."""
    values = breakpoints(h)
    def fails(i):
        return plan(ticks(h, values[i]), mode, budget) is None
    i = first(len(values), fails)
    assert i == 0 or not fails(i-1)
    assert i == len(values) or fails(i)
    return None if i == len(values) else values[i]


def audit():
    verify_catalog(CAT)
    n = 0
    for c in CLASSES:
        for a in subsets(c):
            prices = []
            for t in range(15):
                price = action(a, t)[0]
                assert common(minimal(wait(from_bits(a), t)))[0] == price
                prices.append(price)
                n += 1
            assert prices == sorted(prices) and prices[13] == prices[14]
    print("catalog, labels, independently checked group-times", len(CAT), LABEL, n)
    for mode, k in zip(MODES, (4, 2, 3)):
        sample = Q(1, k) - Q(1, 10000)
        policy = solve(mode, sample)
        assert policy["cost"] == 18 and cutoff(mode, 18) == Q(1, k)
        assert all(row["ticks"] == (len(row["code"])-1)//k for row in policy["leaves"])
        assert all(action(1 << i, 1)[0] > 18 for i, x in enumerate(START)
                   if sites(511 ^ x) in ("12", "34", "47"))
        print(mode, "minimum budget -> first failing latency")
        old = 0
        for b in PRICES_ALL:
            edge = cutoff(mode, b)
            if edge != old:
                print(b, str(edge))
                assert edge is not None and edge > old
                assert solve(mode, old)["cost"] == b
                old = edge
        assert solve(mode, old)["cost"] is None
    print("h, latency, fixed, prefix, probe")
    for h in ("0", "1/2", "1", "2", "3"):
        for ell in ("0", "1/5", "1/4", "1/3", "1/2", "1"):
            print(h, ell, *(solve(m, ell, h)["cost"] for m in MODES))
    print("prefix h=0 latency=1")
    for row in solve("prefix", 1)["leaves"]:
        print(row)


if __name__ == "__main__":
    audit()
