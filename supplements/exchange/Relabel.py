"""Price changes under renaming a b-bit record, b<=3. Pure Python 3.10+.

Inputs describe row numbers, output is one fixed vector of b bits. Free
NOT/constant/fanout, all two-input gates allowed. No free decoder here.
Each integer t is a truth table; bit row of t is the wire value there.
Use bit t of an available-function set to represent the canonical wire t.
"""
from collections import Counter
from itertools import combinations, permutations


def audit(b):
    assert 1 <= b <= 3
    n = 1 << b
    mask = (1 << n) - 1
    wires = 1 << (n - 1)
    raw = tuple(sum(1 << i for i in range(n) if i >> k & 1) for k in range(b))

    def norm(t):
        return min(t, t ^ mask)

    def move(t, perm):
        return norm(sum(1 << i for i, j in enumerate(perm) if t >> j & 1))

    def table(perm):
        return tuple(sorted(move(t, perm) for t in raw))

    def inv(rep):
        vals = [sum(((t >> i) & 1) << j for j, t in enumerate(rep)) for i in range(n)]
        assert sorted(vals) == list(range(n))
        return table([vals.index(i) for i in range(n)])

    def bits(x):
        while x:
            bit = x & -x
            x ^= bit
            yield bit.bit_length()-1

    # Each target has a minimum number of compulsory gates (one for each
    # non-input output), plus some number of auxiliary gates. Greedy closure
    # under compulsory outputs is safe because fanout and reuse are free.
    op = [[0] * wires for _ in range(wires)]
    for x, y in combinations(range(1, wires), 2):
        for z in (x & y, x & ~y, ~x & y, mask ^ (x | y), x ^ y):
            if z:
                op[x][y] |= 1 << norm(z)
        op[y][x] = op[x][y]

    start = sum(1 << norm(t) for t in raw)

    def available(s):
        choices = 0
        for x, y in combinations(bits(s), 2):
            choices |= op[x][y]
        return choices & ~s

    def price(rep):
        target = sum(1 << t for t in rep)
        fixed = (target & ~start).bit_count()
        level = {start}
        for cost in range(wires):
            nxt = set()
            for current in level:
                aux = current & ~(target | start)
                assert aux.bit_count() == cost
                choices = available(current)
                while target & choices:
                    current |= target & choices
                    choices = available(current)
                if not (target & ~current):
                    # Replay the successful set from the raw bits.
                    nodes = start
                    while nodes != current:
                        step = available(nodes) & current
                        assert step
                        nodes |= step
                    assert (nodes & ~start).bit_count() == fixed + cost
                    return fixed + cost
                nxt.update(aux | (1 << z) | start for z in bits(choices))
            level = nxt
        raise AssertionError("incomplete search")

    # Swapping/flipping input bits or output bits preserves gate count.
    autos = [tuple(sum(((i >> j) & 1) << v for v, j in enumerate(sw)) ^ a
                   for i in range(n)) for sw in permutations(range(b)) for a in range(n)]
    multiplicity = Counter(table(p) for p in permutations(range(n)))
    assert set(multiplicity.values()) == {len(autos)}
    prices = {}
    orbits = 0
    for rep in sorted(multiplicity):
        if rep in prices:
            continue
        orbit = {tuple(sorted(move(t, p) for t in rep)) for p in autos}
        assert not (orbit & prices.keys()) and orbit <= multiplicity.keys()
        k = price(rep)
        prices.update(dict.fromkeys(orbit,k))
        orbits += 1
    assert prices.keys() == multiplicity.keys()
    hist = Counter()
    for rep, k in prices.items():
        assert k == prices[inv(rep)]
        hist[k] += multiplicity[rep]
    if b == 3:
        assert prices[23,45,92] == 7
    return orbits, tuple(hist[k] for k in range(max(hist)+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for width, expected in enumerate(((1,(2,)), (2,(8,16)),
                                      (52,(48,288,1440,2448,7488,9216,15552,3840))),1):
        got = audit(width)
        assert got == expected, (width,got)
        print("PASS relabel width",width,"orbits",got[0],"gate histogram",*got[1])
