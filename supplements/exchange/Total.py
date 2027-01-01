"""One static history, one prepaid message, L independent online calls.

Exact exponential solver for small finite problems. Python 3.10+, stdlib.
"""
from functools import cache
from itertools import product
from math import inf

if __package__:
    from .Transfers import Transfer, _nat, _blocks, _audit
    from .Layers import Leaves, optimal
else:
    from Transfers import Transfer, _nat, _blocks, _audit
    from Layers import Leaves, optimal


def options(t, p, pre=None):
    """Every achievable leaf partition with branch lengths, including early stops."""
    _nat(p)
    tests = t.probes if pre is None else tuple(t._mask(w) for w in pre)

    @cache
    def visit(S, left):
        seen = {((S, 0),): S}
        if left:
            for w in tests:
                a, b = S & ~w, S & w
                if not a or not b:
                    continue
                for x, l in visit(a, left-1).items():
                    for y, r in visit(b, left-1).items():
                        cells = tuple(sorted((c, d+1) for c, d in x+y))
                        seen.setdefault(cells, (w, l, r))
        return seen
    return visit(t.full, min(p, t.n-1))


class Weighted:
    """Original-history dynamic program, charging the prefix length at each leaf."""
    def __init__(self, t, lengths, L):
        self.full = t.full
        self.probes = t.probes
        max_base = [0]
        for s in range(1, t.full+1):
            bit = s & -s
            max_base.append(max(max_base[s ^ bit], lengths[bit.bit_length()-1]))
        layers, nodes = [], []
        for task in t.tasks:
            costs, common, tree = [0], [-1], [None]
            for s in range(1, t.full+1):
                bit = s & -s
                acts = common[s ^ bit] & task[bit.bit_length()-1]
                common.append(acts)
                if acts:
                    costs.append(max_base[s])
                    tree.append((acts & -acts).bit_length()-1)
                    continue
                val, node = inf, None
                for w in t.probes:
                    a, b = s & ~w, s & w
                    if a and b and L + max(costs[a], costs[b]) < val:
                        val = L + max(costs[a], costs[b])
                        node = (w, tree[a], tree[b])
                costs.append(val)
                tree.append(node)
            layers.append(tuple(costs))
            nodes.append(tuple(tree))
        self.layers = tuple(layers)
        self.worst = tuple(map(max, zip(*layers)))
        self.nodes = tuple(nodes)


def _recover(layer, budget, cap):
    @cache
    def visit(S, slots):
        if not S:
            return ()
        if slots:
            for block in _blocks(S):
                if layer.worst[block] <= budget:
                    tail = visit(S ^ block, slots-1)
                    if tail is not None:
                        return (block, *tail)
        return None
    return visit(layer.full, cap)


def _walk(tree, x):
    depth = 0
    while isinstance(tree, tuple):
        tree = tree[1+((tree[0] >> x) & 1)]
        depth += 1
    return tree, depth


def replay(t, ans, p, b, L):
    """Replay every request on each actual row and return per-row total charges."""
    rows = []
    for x in range(t.n):
        leaf, ell = _walk(ans["tree"], x)
        assert (leaf >> x) & 1 and ell <= p
        label = ans["labels"][leaf]
        assert label.bit_length() <= b and (ans["online_cells"][label] >> x) & 1
        d = 0
        for j, task in enumerate(t.tasks):
            act, used = _walk(ans["online"][label][j], x)
            assert (task[x] >> act) & 1
            d = max(d, used)
        rows.append(ell + L*d)
    assert max(rows) == ans["cost"]
    return tuple(rows)


def total(t, p, b, L=1, pre=None):
    """Minimize max_x (predepth(x) + L * max_j onlinedepth(x,j)).

    Return None if impossible. Online trees indexed by [message][request].
    Node (probe mask, left, right), pre leaf = row mask, online leaf = action.
    """
    _nat(b)
    if _nat(L) == 0:
        raise ValueError("at least one future request required")
    best = None
    for prefix, tree in options(t, p, pre).items():
        if best and max(d for c, d in prefix) >= best["cost"]:
            continue
        cells = tuple(c for c, _ in prefix)
        lengths = tuple(next(d for c, d in prefix if c >> x & 1) for x in range(t.n))
        weighted = Weighted(t, lengths, L)
        layer = Leaves(weighted, cells)
        cap = min(layer.n, 1 << min(b, layer.n))
        for cost in sorted(set(layer.worst)):
            if cost == inf or (best and cost >= best["cost"]):
                break
            paths = layer.parts(cost)
            if not any(paths[:cap+1]):
                continue
            blocks = _recover(layer, cost, cap)
            assert blocks and len(blocks) <= cap
            unions = tuple(sum(c for i, c in enumerate(cells) if m >> i & 1)
                           for m in blocks)
            labels = {c: j for j, u in enumerate(unions) for c in cells if c & u}
            trees = tuple(tuple(nodes[u] for nodes in weighted.nodes) for u in unions)
            best = dict(cost=cost, tree=tree, labels=labels, online_cells=unions,
                        online=trees, paths=paths, lengths=lengths)
            best["charges"] = replay(t, best, p, b, L)
            break
        if best and not best["cost"]:
            break
    return best


def separate(t, p, b, L=1, pre=None):
    """Best bound obtained by adding two separate worst cases."""
    if _nat(L) == 0:
        raise ValueError("at least one future request required")
    pre = None if pre is None else tuple(pre)
    depths = []
    for u in range(min(_nat(p), t.n-1)+1):
        ans = optimal(t, u, b, pre)
        depths.append(inf if ans is None else ans["depth"])
    return min(u + L*d for u, d in enumerate(depths))


def _brute(t, p, b, L, pre):
    """Independent oracle. Try all message functions and row-wise online budgets.
    Generate a given message before a different deadline on every row.
    """
    @cache
    def can(S, job, limits, elapsed, tests):
        rows = [x for x in range(t.n) if S >> x & 1]
        if min(limits[x] for x in rows) < elapsed:
            return False
        actions = -1
        for x in rows:
            actions &= job[x]
        if actions:
            return True
        return any(can(S & w, job, limits, elapsed+1, tests)
                   and can(S & ~w, job, limits, elapsed+1, tests)
                   for w in tests if 0 < (S & w) < S)

    best = inf
    for h in product(range(1 << b), repeat=t.n):
        cells = tuple(sum(1 << x for x in range(t.n) if h[x] == y) for y in set(h))
        report = tuple(1 << i for i in h)
        if not can(t.full, report, (p,)*t.n, 0, pre):
            continue
        for limits in product(range(t.n), repeat=t.n):
            if L*max(limits) >= best:
                continue
            if not all(can(c, job, limits, 0, t.probes) for c in cells for job in t.tasks):
                continue
            for price in range(L*max(limits), p+L*max(limits)+1):
                if price >= best:
                    break
                deadlines = tuple(min(p, price-L*d) for d in limits)
                if can(t.full, report, deadlines, 0, pre):
                    best = price
                    break
    return best


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    five = Transfer([[1, 2, 4, 8, 16]], (3, 1, 4, 8))
    unknown = Transfer([[1, 1, 2, 4, 8], [1, 2, 4, 4, 8]], five.probes)
    for t in (five, unknown):
        ans = total(t, 3, 2, 2)
        assert ans["cost"] == 3 and separate(t, 3, 2, 2) == 4
        assert max(ans["lengths"]) == 3
        assert sorted(ans["charges"]) == [2, 3, 3, 3, 3]
    four = Transfer([[1, 2, 4, 8]], (1,))
    for L in range(1, 6):
        assert total(four, 2, 2, L, (3, 4))["cost"] == L+1
        assert separate(four, 2, 2, L, (3, 4)) == L+2
    assert total(four, 1, 2, 1, (3, 4)) is None
    print("PASS total: five rows, same probes 3 < 4 for both workloads; four rows, separate probes L+1 < L+2")
    for r in range(1, 4):
        n = (1 << r)+1
        probes = (3, 1, *(sum(1 << x for x in range(2, n) if (x-1) >> i & 1)
                          for i in range(r)))
        t = Transfer([[1 << x for x in range(n)]], probes)
        assert total(t, r+1, r, r)["cost"] == r+1
        assert separate(t, r+1, r, r) == 2*r
        n = r+3
        pre = (3, *(1 << i for i in range(2, n-1)))
        t = Transfer([[1 << x for x in range(n)]], (1,))
        b = (r+1).bit_length()
        assert total(t, r+1, b, r, pre)["cost"] == r+1
        assert separate(t, r+1, b, r, pre) == 2*r+1
    print("PASS sharp two-stage bounds: R = 1, 2, 3 in both families")
    tested = checked = 0
    for task in product((1, 2, 3), repeat=3):
        t = Transfer([task, [1, 1, 2]], (1, 2))
        for pre in ((1, 2), (4,)):
            for p in range(3):
                for b in range(2):
                    for L in (1, 2):
                        ans = total(t, p, b, L, pre)
                        assert ans["cost"] == _brute(t, p, b, L, pre)
                        tested += 1
        for prefix in options(t, 2):
            cells = tuple(c for c, _ in prefix)
            ell = tuple(next(d for c, d in prefix if c >> x & 1) for x in range(t.n))
            layer = Leaves(Weighted(t, ell, 2), cells)
            for price in sorted(set(layer.worst)):
                _audit(layer, price)
                checked += 1
    print("PASS", tested, "same-history comparisons,", checked, "weighted transfer audits")


if __name__ == "__main__":
    main()
