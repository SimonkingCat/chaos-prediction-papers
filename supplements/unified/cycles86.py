"""Finite universal reachability via marked determinants. Python 3.10+, no dependencies.

The graph must already implement one fixed observation-based policy, including
all physical outcomes and the policy memory. Parallel edges count separately.
All polynomial tuples are in ascending order. Zero is (0,).
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path


def _trim(poly):
    while len(poly) > 1 and not poly[-1]:
        poly.pop()
    return tuple(poly)


def _det(rows, starts, marked):
    """det(I-z(A+f_marked s^T)) by exact trace identities."""
    n = len(rows)
    power = [{i: 1} for i in range(n)]
    traces, d = [0], [1]
    for k in range(1, n + 1):
        # Left multiply. Each marked row adds the same sum of start rows.
        extra = Counter()
        if marked:
            for j in starts:
                extra.update(power[j])
        nxt = []
        for i, row in enumerate(rows):
            out = dict(extra) if i in marked else {}
            for j, w in row:
                for a, v in power[j].items():
                    out[a] = out.get(a, 0) + w * v
            nxt.append(out)
        power = nxt
        traces.append(sum(row.get(i, 0) for i, row in enumerate(power)))
        q, r = divmod(-sum(d[k-j] * traces[j] for j in range(1, k+1)), k)
        if r:
            raise ArithmeticError("inexact determinant coefficient")
        d.append(q)
    return d


def _check_horizon(h):
    if type(h) is not int or h < 0:
        raise ValueError("expected a nonnegative integer horizon")


@dataclass(frozen=True)
class Certificate:
    den: tuple
    fail: tuple
    success: tuple
    live: tuple

    @property
    def ok(self):
        return self.den == (1,) and self.fail == (0,)

    @property
    def deadline(self):
        return len(self.success) - 1 if self.ok else None

    @property
    def first_failure(self):
        return next((i for i, c in enumerate(self.fail) if c), None)

    def within(self, h):
        """Every execution has stopped successfully by h steps, inclusive."""
        _check_horizon(h)
        return self.ok and self.deadline <= h

    def counts(self, h):
        """First successes, first failures, still live, each for dates 0..h."""
        _check_horizon(h)

        def expand(num):
            coeff = []
            for i in range(h+1):
                c = num[i] if i < len(num) else 0
                coeff.append(c - sum(self.den[j] * coeff[i-j]
                                     for j in range(1, min(i+1, len(self.den)))))
            return tuple(coeff)
        return tuple(map(expand, (self.success, self.fail, self.live)))


def audit(edges, starts, good, bad=()):
    """Audit every maximal execution of a finite graph.

    edges maps hashable vertices to successor iterables. Repeated starts collapse
    to a set. Both terminal types cut off successors. A missing/empty successor
    list at any other reachable vertex means failure.
    """
    good, bad = set(good), set(bad)
    if good & bad:
        raise ValueError("good and bad must be disjoint")
    order = list(dict.fromkeys(starts))
    if not order:
        raise ValueError("no initial state")
    roots = range(len(order))
    idx = {v: i for i, v in enumerate(order)}
    rows, yes, no = [], set(), set()
    for i, v in enumerate(order):  # queue also stores the discovery order
        links = ()
        if v in good:
            yes.add(i)
        elif v in bad:
            no.add(i)
        else:
            links = tuple(edges.get(v, ()))
            if not links:
                no.add(i)
        for w in links:
            if w not in idx:
                idx[w] = len(order)
                order.append(w)
        rows.append(tuple(Counter(idx[w] for w in links).items()))
    den = _det(rows, roots, set())

    def num(marked):
        if not marked:
            return (0,)
        other = _det(rows, roots, marked)
        return _trim([a-b for a, b in zip(den[1:], other[1:])])

    return Certificate(_trim(den.copy()), num(no), num(yes),
                       num(set(range(len(rows))) - yes - no))


@cache
def _network():
    from importlib.util import module_from_spec, spec_from_file_location
    path = Path(__file__).resolve().parents[1] / "decision" / "snapshot.py"
    spec = spec_from_file_location("snapshot86", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rescue_audit(states, word, budget, wait=0):
    """One seven-site message fibre, no extra readings. Time includes waiting."""
    _check_horizon(wait)
    model = _network()
    seq = (0,) * wait + tuple(word)
    if any(type(a) is not int or not 0 <= a <= 7 for a in seq):
        raise ValueError("invalid action")
    states = tuple(states)
    if any(x not in model.START for x in states):
        raise ValueError("unknown initial state")
    roots = [(x, 0) for x in states]
    edges, good, bad = {}, set(), set()
    layer = set(states)
    amount = 0
    for i in range(len(seq) + 1):
        if not amount <= budget:
            bad.update((x, i) for x in layer)
            break
        if i == len(seq):
            for x in layer:
                (good if x == model.GOAL else bad).add((x, i))
            break
        a = seq[i]
        amount += model.PRICES[a]
        following = set()
        for x in layer:
            y = model.F[x] | model.ACT[a]
            edges[x, i] = [(y, i+1)]
            following.add(y)
        layer = following
    return audit(edges, roots, good, bad)


def _crosscheck():
    # Independent, direct path counts. The first n transitions suffice to see
    # a repeated live vertex, and the power-series check continues beyond n.
    n, limit, tested = 3, 7, 0
    for mask in range(1 << (n*n)):
        edges = {i: [j for j in range(n) if (mask >> (n*i+j)) & 1] for i in range(n)}
        for labels in product(range(3), repeat=n):
            good = {i for i in range(n) if labels[i] == 1}
            bad = {i for i in range(n) if labels[i] == 2}
            cert = audit(edges, [0], good, bad)
            live, counts = [0], []
            for h in range(limit + 1):
                y = sum(i in good for i in live)
                waiting = [i for i in live if labels[i] == 0 and edges[i]]
                counts.append((y, len(live) - y - len(waiting), len(waiting)))
                assert cert.within(h) == (not waiting and not any(t[1] for t in counts))
                live = [j for i in waiting for j in edges[i]]
            assert cert.counts(limit) == tuple(zip(*counts))
            assert cert.ok == (not counts[n][-1] and not any(t[1] for t in counts))
            tested += 1
    print("PASS exhaustive three vertices, one root, cases", tested)
    # Now mix multiple roots, parallel edges, deadlocks, cycles and stopping.
    c = audit({0: [1, 1, 2], 1: [2], 7: [7]}, [0, 3, 2, 0], [1, 3])
    assert c.counts(1) == ((1, 2), (1, 1), (1, 0)) and c.first_failure == 0
    assert audit({7: [7]}, [1], [1]).within(0)
    c = audit({0: [1, 2], 2: [2]}, [0], [1])
    assert c.den == (1, -1) and c.success == (0, 1, -1)
    assert c.fail == (0,) and c.first_failure is None and not c.ok
    print("PASS parallel, multiple roots, deadlock, terminal cut and cancellation")


def _seven():
    model = _network()
    leaves = {}
    for x in model.START:
        a = (x >> 2) & 1
        b = (x >> (3+a)) & 1
        w = ("334", "6444030", "444036", "4640304")[2*a+b]
        leaves.setdefault(w, []).append(x)
    for w, group in sorted(leaves.items()):
        word = tuple(map(int, w))
        assert sum(model.PRICES[a] for a in word) == 18
        c = rescue_audit(group, word, 18)
        assert c.ok and c.deadline == len(w)
        assert c.success == (0,) * len(w) + (len(group),)
        assert not c.within(len(w)-1) and c.within(len(w))
        print("PASS", w, "group", len(group), "deadline", c.deadline)
    assert len(model.START) == 29 and max(model.V[x] for x in model.START) == 18
    c = rescue_audit(leaves["334"], (3, 3, 4), 17)
    assert c.den == (1,) and c.fail == (0, 0, 0, 1) and not c.ok
    init = model.GOAL ^ 4  # site 3 off, registers initially on
    c = audit({i: [x] for i, x in enumerate(model.F)}, [init], [model.GOAL])
    assert c.den == (1, 0, -1) and c.fail == c.success == (0,) and not c.ok
    print("PASS budget 17 fails at step 3 on 34, passive 3 enters a 2-cycle")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    _crosscheck()
    _seven()
