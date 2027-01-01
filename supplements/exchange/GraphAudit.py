"""Independent lower bounds and concrete sender replays for Structure.md.

Use actual edge-value truth tables. No rank or optimal component order
enters the partition oracle. Python 3.10+, standard library, run with -B.
"""
from functools import cache
from itertools import combinations
from math import prod

if __package__:
    from .exchange87 import graph
else:
    from exchange87 import graph

if not __debug__:
    raise RuntimeError("run without -O")


# Component orders minus one; sizes of the read-once vertex functions.
CASES = (
    ((2,), (2, 2, 2)),
    ((3,), (2, 3, 1, 2)),
    ((2, 1), (2, 2, 1, 1, 2)),
    ((1, 2), (1, 1, 2, 1, 1)),
    ((2, 2, 1), (1,) * 8),
    ((1, 1, 1, 1), (1,) * 8),
    ((2, 3), (1, 1, 1, 1, 1, 2, 1)),
)


def partitions(mask):
    """Put the first available index in the next block, avoiding duplicates."""
    if not mask:
        yield ()
        return
    block = mask
    while block:
        if block & (mask & -mask):
            for tail in partitions(mask ^ block):
                yield (block, *tail)
        block = (block - 1) & mask


def lower_bounds(target, n):
    """For each possible component partition, count distinct outside effects.
    Admit arbitrary local class encoders, charging only connectivity.
    """
    rows = range(1 << n)

    @cache
    def classes(block):
        inside = [x for x in rows if x & block == x]
        outside = [x for x in rows if not x & block]
        return len({tuple(target[x | y] for y in outside) for x in inside})

    costs = {}
    count = 0
    for parts in partitions((1 << n) - 1):
        count += 1
        levels = [classes(block) for block in parts]
        key = sum((a - 1).bit_length() for a in levels), prod(levels)
        costs[key] = min(costs.get(key, n), n - len(parts))
    return costs, count


def example(ranks, sizes, mixed):
    """Build read-once expressions and a connected path or cycle in each group."""
    n = sum(sizes)
    assert len(sizes) == sum(ranks) + len(ranks)
    groups, trees, edges, blocks = [], [], [], []
    cursor = 0
    for i, size in enumerate(sizes):
        term = cursor
        blocks.append(((1 << size) - 1) << cursor)
        for k in range(1, size):
            op = ('&', '|', '^')[(i+k) % 3] if mixed else '&'
            term = (op, term, cursor + k)
        cursor += size
        trees.append(term)
    cursor = 0
    for r in ranks:
        vertices = tuple(range(cursor, cursor + r + 1))
        groups.append(vertices)
        edges.extend(zip(vertices, vertices[1:]))
        if not mixed and r > 1:
            edges.append((vertices[-1], vertices[0]))
        cursor += r + 1

    @cache
    def values(term):
        if isinstance(term, int):
            return tuple((x >> term) & 1 for x in range(1 << n))
        op, a, b = term
        return tuple({'&': x & y, '|': x | y, '^': x ^ y}[op]
                     for x, y in zip(values(a), values(b)))

    target = list(zip(*(values(('^', trees[a], trees[b])) for a, b in edges)))
    assert all(any(target[x] != target[x ^ (1 << i)] for x in range(1 << n))
               for i in range(n))

    def replay(opened, removed):
        """Expand the plan to individual wires and count unique gates by reuse."""
        wires = []
        for j, vertices in enumerate(groups):
            if j in opened:
                wires.extend(trees[a] for a in vertices)
            else:
                root = trees[vertices[0]]
                wires.extend(('^', root, trees[a]) for a in vertices[1:])
        for _ in range(removed):
            k = next(i for i, term in enumerate(wires) if isinstance(term, tuple))
            _, a, b = wires.pop(k)
            wires.extend((a, b))
        seen = set()

        def visit(term):
            if isinstance(term, tuple) and term not in seen:
                seen.add(term)
                visit(term[1])
                visit(term[2])

        for wire in wires:
            visit(wire)
        decoder = {}
        for word, answer in zip(zip(*map(values, wires)), target):
            assert decoder.setdefault(word, answer) == answer
        return len(wires), len(decoder), len(seen)

    return target, blocks, cache(replay)


def check_full(ranks, sizes, mixed):
    n = sum(sizes)
    target, _, replay = example(ranks, sizes, mixed)
    costs, count = lower_bounds(target, n)
    checks = 0
    for b in range(n + 2):
        assert graph(ranks, n, b, reads=n-1) is None
        for m in range(1, (1 << n) + 2):
            lower = min((cost for (w, k), cost in costs.items()
                         if w <= b and k <= m), default=None)
            plan = graph(ranks, n, b, labels=m)
            checks += 1
            if lower is None:
                assert plan is None
                continue
            assert plan is not None
            bits, labels, gates = replay(tuple(plan['vertex_outputs_for']),
                                         plan['removed_tree_gates'])
            assert bits == plan['used_bits'] and bits <= b and labels <= m
            assert gates == plan['gates'] == lower
    return count, checks


def check_splices(ranks, sizes):
    """At tight capacity the message is constant on each target fiber.
    For each unordered cut, find two same-target rows with legal recombinations
    that change the edge values. This rules out every disconnected encoder.
    """
    assert len(ranks) == 1
    target, blocks, replay = example(ranks, sizes, False)
    n, r = sum(sizes), ranks[0]
    full = (1 << n) - 1
    allowed = {x for x in range(1 << n)
               if all((~x & group).bit_count() <= 1 for group in blocks)}
    assert len(allowed) < len(target)
    assert len({target[x] for x in allowed}) == 1 << r
    assert all(any((y := x ^ (1 << i)) in allowed and target[y] != target[x]
                   for x in allowed) for i in range(n))
    pairs = [(x, y) for x, y in combinations(sorted(allowed), 2)
             if target[x] == target[y]]
    for cut in range(1, full, 2):
        other = full ^ cut
        for x, y in pairs:
            z, w = (x & cut) | (y & other), (y & cut) | (x & other)
            if z in allowed and w in allowed and target[z] != target[x] and target[w] != target[x]:
                break
        else:
            raise AssertionError((sizes, cut))
    # This plan already works on the entire cube, hence also on the promise.
    plan = graph(ranks, n, n, labels=1 << r)
    assert replay(tuple(plan['vertex_outputs_for']), plan['removed_tree_gates']) == (
        r, 1 << r, n-1)
    assert plan['gates'] == n-1
    return len(allowed), (1 << (n-1)) - 1


def main():
    full = [check_full(ranks, sizes, mixed) for ranks, sizes in CASES
            for mixed in (False, True)]
    print('PASS full cubes:', len(full), 'fixtures,', sum(c for c, _ in full),
          'partitions,', sum(k for _, k in full), 'width/label settings')
    promised = [check_splices(ranks, sizes) for ranks, sizes in CASES if len(ranks) == 1]
    print('PASS correlated AND:', len(promised), 'fixtures,',
          sum(rows for rows, _ in promised), 'legal rows,',
          sum(cuts for _, cuts in promised), 'unordered cuts with legal splices')


if __name__ == '__main__':
    main()
