"""R89: memory under repeated correlated closures in the seven-unit system.

Masks and observations use bit i-1 for site i. A rule sees only the physical
observation and its current label; it predicts the natural next display.
The next closure is unknown. Costs exclude the initial placement of the label.
"""
from functools import cache
from pathlib import Path
import sys

if __package__:
    from ..decision.snapshot import START, F
    from ..frontiers.DynamicSeven import INITIAL, clockless
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from supplements.decision.snapshot import START, F
    from supplements.frontiers.DynamicSeven import INITIAL, clockless

A, B = 383, 506
PRE = tuple(sorted(set(F)))
INIT = tuple(512 + x for x in START)  # initial vertices have no extra closure


def critical(d):
    return d & 5 == 5 and F[A & ~d] % 128 != F[B & ~d] % 128


def _masks(masks):
    if not isinstance(masks, (tuple, list)) or any(
            type(d) is not int or d < 0 or d >= 128 for d in masks):
        raise ValueError("masks must list closure masks between 0 and 127")
    return tuple(sorted(set(masks) | {0}))


def _edges(vertex, masks):
    for d in (masks if vertex < 512 else (0,)):
        x = vertex & 511 & ~d
        yield x % 128, F[x]


def _graph(masks):
    """All reachable pre-closure rows, including distinct initialization rows."""
    graph = {}
    queue = list(INIT)
    seen = set(INIT)
    for v in queue:
        graph[v] = tuple(sorted(set(_edges(v, masks))))
        for _, z in graph[v]:
            if z not in seen:
                queue.append(z)
                seen.add(z)
    return graph


def _four(graph):
    """Exact four-color decision with A, B identified. May take exponential time."""
    alias = lambda v: A if v == B else v
    adj = {alias(v): set() for v in graph}
    seen = {}
    for v, edges in graph.items():
        i = alias(v)
        for o, y in edges:
            block = seen.setdefault(o, {})
            for j, z in block.items():
                if y != z:
                    if i == j:
                        return None
                    adj[i].add(j)
                    adj[j].add(i)
            block[i] = y
    # A forced 4-clique from t=1. Fix the four names without loss.
    used = {127 + 128*h: h for h in range(4)}

    def visit():
        if len(used) == len(adj):
            return True
        best, key, banned = None, (-1, -1), set()
        for v, row in adj.items():
            if v not in used:
                taken = {used[x] for x in row if x in used}
                if len(taken) == 4:
                    return False
                if (len(taken), len(row)) > key:
                    best, key, banned = v, (len(taken), len(row)), taken
        for c in [(best // 128 + i) % 4 for i in range(4)]:
            if c not in banned:
                used[best] = c
                if visit():
                    return True
                del used[best]
        return False

    if not visit():
        return None
    return {v: used[alias(v)] for v in graph}


def _swap(v, switch):
    h = (v // 128) % 4
    return 5-h if switch and h >= 2 else h


def _single(v, d):
    u = v % 128
    return _swap(v, u == 122 if d & 5 == 5 else (u & ~d) == (122 & ~d))


def _small(graph, masks):
    if len(masks) <= 2:
        return {v: _single(v, masks[-1]) for v in graph}
    if all(d.bit_count() <= 1 for d in masks):
        if {1, 4} <= set(masks):
            if set(masks) & {8, 16, 32}:
                return None
            return {v: _swap(v, v % 128 == 122) for v in graph}
        bit = 1 if 1 not in masks else 4
        return {v: _swap(v, not v & bit) for v in graph}
    return _four(graph)


def _verify(graph, c):
    """Compile only visible actions. Maximize total writes for this table."""
    table = {}
    for v in graph:
        for o, y in graph[v]:
            key = o, c[v]
            ans = y % 128, c[y]
            if table.setdefault(key, ans) != ans:
                raise RuntimeError("label collision")
    if c[A] != c[B]:
        return table, None
    h = dict.fromkeys(graph, 0)
    for _ in range(16):
        new = {v: max(h[y] + int(c[v] != c[y]) for _, y in edges)
               for v, edges in graph.items()}
        if new == h:
            return table, max(h[v] for v in INIT)
        h = new
    raise RuntimeError("unexpected cost cycle")


@cache
def _build(masks, extra):
    if masks == (0,):
        return 4, dict(zip(INIT, map(int, INITIAL))), clockless(), 1
    graph = _graph(masks)
    forbidden = [d for d in masks if critical(d)]
    if forbidden:
        minimum, c = None, None
    else:
        c = _small(graph, masks)
        minimum = 4 if c is not None else 5
        if c is None and extra:
            c = {v: 4 if v in (A, B) else (v // 128) % 4 for v in graph}
    if c is None:
        c = {v: (v // 128) % 4 for v in graph}
    table, bound = _verify(graph, c)
    return minimum, c, table, bound


def report(masks, labels=4):
    """Optimal worst long-run write rate and a certified controller upper bound."""
    masks = _masks(masks)
    if type(labels) is not int or labels < 4:
        raise ValueError("at least four labels required")
    minimum, _, table, bound = _build(masks, labels >= 5)
    return dict(masks=list(masks), labels=labels, minimum_labels=4,
                minimum_bounded_labels=minimum, rate=int(bound is None),
                policy_bound=bound, keys=len(table),
                critical_masks=[d for d in masks if critical(d)])


def replay(masks, closed, shocks, labels=4):
    """closed is an initial closure mask. shocks begins with epoch 1."""
    info = report(masks, labels)
    masks = tuple(info["masks"])
    if (type(closed) is not int or 511-closed not in START or
            not isinstance(shocks, (list, tuple)) or
            any(type(d) is not int or d not in masks for d in shocks)):
        raise ValueError("invalid initial or later closure")
    _, c, table, _ = _build(masks, labels >= 5)
    y = 511-closed
    m = c[512+y]
    rows = []
    for d in [0, *shocks]:
        x = y & ~d
        o = x % 128
        prediction, new = table[o, m]
        y = F[x]
        if prediction != y % 128 or (masks != (0,) and new != c[y]):
            raise RuntimeError("incorrect prediction")
        rows.append(dict(open_mask=o, label=m, natural_next=prediction,
                         next_label=new, rewrite=m != new))
        m = new
    info.update(rows=rows, writes=sum(r["rewrite"] for r in rows))
    return info


def _rank():
    """Reconstruct the 4-bit per state audit in Lean, independently from F."""
    h = [0]*512
    edges = [{F[y & ~d] for d in range(128)} for y in range(512)]
    def w(y, z):
        return int(y != z and {y, z} != {A, B})
    for _ in range(16):
        updated = [max(h[z] + w(y, z) for z in row)
                   for y, row in enumerate(edges)]
        if updated == h:
            break
        h = updated
    assert max(h) == 14 and max(h[y] for y in PRE) == 13
    assert all(h[z]+w(y,z) <= h[y] for y, row in enumerate(edges) for z in row)
    lean = Path(__file__).with_name("Shock89.lean").read_text(encoding="utf-8")
    for name, values, width in [("raw", F, 9), ("heights", h, 4)]:
        packed = sum(x << (width*j) for j, x in enumerate(values))
        assert "def " + name + " := " + hex(packed) + "\n" in lean


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    _rank()
    assert len(PRE) == 152 and len(INIT) == 29
    assert (F[507], F[A], F[B]) == (A, B, A)
    assert {F[x] for x in START if F[x] % 128 == 127} == {127,255,383,511}
    assert len({F[y] % 128 for y in (127,255,383,511)}) == 4
    bad = [i for i in range(128) if critical(i)]
    assert len(bad) == 24 and 5 in bad and 39 not in bad
    print("PASS 512 states x 128 masks, rank <= 14 and Lean tables agree")
    for d in range(128):
        r = report([d])
        assert r["minimum_bounded_labels"] == (None if d in bad else 4)
        assert r["rate"] == int(d in bad)
        if d not in bad:
            assert r["policy_bound"] <= 14
            trial = _four(_graph(_masks([d])))
            assert trial is not None
            _, bound = _verify(_graph(_masks([d])), trial)
            assert bound <= 14
        else:
            assert report([d], labels=128)["rate"] == 1
            assert _four(_graph(_masks([d]))) is None
    print("PASS 128 fixed closures, 24 force unit write rate, 104 admit four labels")
    hard = 0
    for u in range(128):
        family = [1 << i for i in range(7) if u >> i & 1]
        need_five = u & 5 == 5 and u & 56 != 0
        hard += int(need_five)
        a = report(family)
        assert a["minimum_bounded_labels"] == 4 + int(need_five)
        assert a["rate"] == int(need_five)
        graph = _graph(_masks(family))
        trial = _four(graph)
        assert (trial is None) == need_five
        if trial is not None:
            assert _verify(graph, trial)[1] <= 14
        assert report(family, 5)["policy_bound"] <= 10
    assert hard == 28
    print("PASS 128 single-site families, 28 require five labels, 100 require four")
    all_safe = [i for i in range(128) if i not in bad]
    assert report(all_safe, labels=5)["policy_bound"] == 10
    assert report(all_safe)["rate"] == 1
    assert report([3, 6])["minimum_bounded_labels"] == 4
    for D in [[5], [1, 4, 8], [1, 4, 16], [1, 4, 32]]:
        assert all(r["rewrite"] for r in replay(D, 4, [0]*100)["rows"][1:])
    singles = [1 << i for i in range(7)]
    for x in START:
        assert replay([], 511-x, [0]*30)["writes"] <= 1
        seq = (singles + [0]) * 20
        r = replay(singles, 511-x, seq, 5)
        assert r["writes"] <= 10
    print("PASS all 104 noncritical masks jointly, five-label policy bound 10")



def clock_rate(period=None, labels=4):
    """Arbitrary later closures. Return exact minimax asymptotic rate as a ratio.

    The same result applies whenever the closure menu includes 0, 4, 5, 16, 20.
    period=None is a full clock.
    """
    from fractions import Fraction
    if type(labels) is not int or labels < 4:
        raise ValueError("at least four labels required")
    if period is not None and (type(period) is not int or period < 1):
        raise ValueError("period must be a positive integer or None")
    p = period if period is not None else (4 if labels == 4 else 2)
    if labels >= 5:
        q = Fraction(p % 2, p)
    elif p == 2:
        q = Fraction(1)
    else:
        q = Fraction((p+1)//2, p)
    return dict(period=period, labels=labels, numerator=q.numerator,
                denominator=q.denominator, bounded=q == 0)


def _pair(p, t):
    """Labels of lag 3 and lag 2 in the four-label optimum, respectively."""
    if p % 4 == 2 and p >= 6:
        if t < 6:
            return [(3, 2), (2, 3), (2, 1), (1, 2), (1, 3), (3, 1)][t]
        t -= 6
        k = (p-6)//2
    else:
        k = 2*((p+1)//4)
    return (2, 3) if t < k and t % 2 else (3, 2)


def _phase_label(p, t, labels, y):
    h = y//128
    if labels == 4:
        a, b = _pair(p, t)
        return (0, 6-a-b, b, a)[h]
    if y == B:
        return 2 if t % 2 else 4
    if h == 2:
        return 4 if t % 2 else 2
    return h


def check_clocks():
    from fractions import Fraction
    assert [(x, F[x]) for x in range(512)
            if x & ~F[x] == 0 and x//128 == F[x]//128] == [
                (0, 0), (478, 478), (479, 479), (510, 511), (511, 511)]
    assert all(F[y & ~d] != y for y in (A, B) for d in range(128))
    assert [F[(511-d)] for d in (20, 16, 4, 0)] == [127,255,383,511]
    assert len({F[122+128*h] % 128 for h in range(4)}) == 4
    for p in range(1, 65):
        for labels in (4, 5):
            for t in range(p):
                decode = {}
                for y in range(512):
                    m = _phase_label(p, t, labels, y)
                    assert 0 <= m < labels and decode.setdefault(m, y//128) == y//128
            rates = []
            for orbit in [(0,), (478,), (479,), (511,), (A, B), (B, A)]:
                seq = [_phase_label(p, t % p, labels, orbit[t % len(orbit)])
                       for t in range(2*p+1)]
                rates.append(Fraction(sum(x != y for x, y in zip(seq, seq[1:])), 2*p))
            r = clock_rate(p, labels)
            assert max(rates) == Fraction(r["numerator"], r["denominator"])
    print("PASS phase rules, 64 periods x 2 label budgets, all six steady paths")


if __name__ == "__main__":
    main()
    check_clocks()
