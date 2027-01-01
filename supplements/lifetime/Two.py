"""R90. Construct a common linear sketch from one large cell and fixed reads."""
from collections import Counter
from itertools import product
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def valid(cell, s, read):
    outputs = {}
    for x in cell:
        y = (x & s).bit_count() % 2
        if outputs.setdefault(x & read, y) != y:
            return False
    return True


def linearize(n, cell, rows):
    """Return two masks, a (combination, correction mask) per row, and route."""
    rows = list(rows)
    cell = set(cell)
    if (4 * len(cell) < 1 << n or not all(0 <= x < 1 << n for x in cell)
            or not all(0 <= s < 1 << n and 0 <= r < 1 << n and
                       r.bit_count() <= 3 and valid(cell, s, r) for s, r in rows)):
        raise ValueError("need a large cell with valid fixed reads of size <= 3")
    active = 0
    for s, r in rows:
        active |= s & ~r
    edges = {(i, j) for s, r in rows for i in bits(s & ~r)
             for j in bits(active & ~(s | r))}

    def span(c):
        a, b = (sum(i for i in c if c[i] & k) for k in (1, 2))
        return [0, a, b, a ^ b]

    def finish(c, route):
        masks = span(c)
        repairs = []
        for s, r in rows:
            k = min(range(4), key=lambda t: (s ^ masks[t]).bit_count())
            patch = s ^ masks[k]
            assert patch.bit_count() <= r.bit_count()
            repairs.append((k, patch))
        return masks[1:3], repairs, route

    if not edges:
        return finish(dict.fromkeys(bits(active), 1), "no-edge")
    i, j = min(edges)
    f = {x ^ shift: t for t, shift in enumerate((0, i, j, i ^ j)) for x in cell}
    assert 4 * len(cell) == len(f) == 1 << n

    def colors(x):
        c = {u: f[x] ^ f[x ^ u] for u in bits(active)}
        assert all(c.values()) and all(c[u] != c[v] for u, v in edges)
        return c

    c = colors(0)
    masks = span(c)
    for s, r in rows:
        if all((s ^ t) & ~r for t in masks):
            p = next(bits(s & ~r))
            c = colors(p)
            assert all(c[u] == c[p] for u in bits(s & ~r))
            assert sum(t != c[p] for t in c.values()) <= 3
            a, b = sorted({1, 2, 3} - {c[p]})
            if not any({c[u], c[v]} == {a, b} for u, v in edges):
                return finish({u: a if t == b else t for u, t in c.items()}, "merge")
            return finish(c, "repair")
    return finish(c, "direct")


def check(n, cell, rows):
    (a, b), patches, route = linearize(n, cell, rows)
    assert len(rows) == len(patches)
    for (s, r), (k, patch) in zip(rows, patches):
        assert patch.bit_count() <= r.bit_count()
        assert patch ^ (a if k & 1 else 0) ^ (b if k & 2 else 0) == s
    return route


if __name__ == "__main__":
    # Exhaust every large cell of four coordinates, with every valid row at once.
    from itertools import combinations
    counts = Counter()
    size = 0
    all_rows = list(product(range(16), range(15)))
    for m in range(4, 17):
        for cell in combinations(range(16), m):
            rows = [(s, r) for s, r in all_rows if valid(cell, s, r)]
            size += len(rows)
            counts[check(4, cell, rows)] += 1
    print("n=4 cells:", sum(counts.values()), "rows:", size, dict(counts))
    # Three distinct colors, then collapse; move to a new base point.
    q = [0, 1, 2, 0, 3, 0, 0, 1]
    cell = [z | y << 3 for z, y in enumerate(q)]
    rows = [(7, 24), (8, 7), (16, 7)]
    assert check(5, cell, rows) == "merge"
    print("three-color example:", linearize(5, cell, rows))
    # An extra bit flips both graph outputs. The two output equations
    # generate a triangle on the last three coordinates.
    cell = [z | (y ^ (3*w)) << 3 | w << 5
            for z, y in enumerate(q) for w in range(2)]
    rows = [(7, 56), (8 | 32, 7), (16 | 32, 7)]
    assert check(6, cell, rows) == "repair"
    print("triangle example:", linearize(6, cell, rows))
    rng = Random(90)
    counts = Counter()
    for _ in range(500):
        cell = [z | rng.randrange(4) << 3 for z in range(8)]
        rows = [(s, r) for s, r in product(range(32), repeat=2)
                if r.bit_count() <= 3 and valid(cell, s, r)]
        rng.shuffle(rows)
        counts[check(5, cell, rows)] += 1
    print("n=5 sampled graphs:", sum(counts.values()), dict(counts))
