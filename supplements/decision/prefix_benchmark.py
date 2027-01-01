"""Exact arbitrary-question relaxation for paper 16. Keep active_frontier.py beside it."""
from fractions import Fraction as Q
from itertools import product
from heapq import heapify, heappop, heappush
from active_frontier import Experiment, STARTS, REPORT, GOAL, V, price, forward

if not __debug__:
    raise RuntimeError("Enable assertions.")


def word(masks, expected):
    """Check optimal common control cost for a subset sharing one report."""
    states = [GOAL ^ mask for mask in masks]
    assert len({REPORT[x] for x in states}) == 1
    game = Experiment('')
    game.start = game.pack((x, 0, 0, 0) for x in states)
    tree = game.solve((expected,))
    assert tree and tree[-1] == ('stop',)
    assert sum(price[j] for j in tree[:-1]) == expected
    for x in states:
        for j in tree[:-1]:
            x = forward(x, j)
        assert x == GOAL
    if expected > V[states[0]]:
        assert not game.solve((expected-1,))
    game.edges.cache_clear()


def menus():
    groups = {}
    for x in STARTS:
        groups.setdefault(REPORT[x], []).append(GOAL ^ x)
    base = []
    for report, masks in groups.items():
        hard = tuple(sorted(masks)) in ((3, 24, 72), (18, 66))
        word(masks, report[2] + (2 if hard else 0))
        if not hard:
            base.append(report[2])
    assert len(groups) == 21 and len(base) == 19
    word((3, 72), 12)
    word((24,), 12)
    word((18,), 4)
    word((66,), 4)
    return [base + a + b for a, b in product(([14], [12, 12]), ([6], [4, 4]))]


def minimax(costs, p):
    q = list(costs)
    heapify(q)
    while len(q) > 1:
        heappop(q)
        heappush(q, heappop(q) + p)
    return q[0]


# Triples are (left endpoint, intercept, slope). The last piece is unbounded.
IDEAL = [(0,18,1), (Q(8,5),10,6), (2,18,2), (Q(8,3),10,5),
         (4,14,4), (6,8,5), (10,18,4), (12,6,5)]
# Supplied by the independent active_frontier.py price checks.
PHYSICAL = [(0,18,2), (Q(3,2),12,6), (Q(10,3),22,3), (4,10,6), (5,20,4),
            (Q(16,3),4,7), (8,20,5), (10,10,6), (15,40,4), (18,22,5),
            (27,49,4), (31,18,5)]


def value(curve, p):
    _, c, k = max(row for row in curve if row[0] <= p)
    return c + k*p


if __name__ == '__main__':
    choices = menus()
    # Each candidate has <=23 leaves, so after removing unary vertices
    # all root-to-leaf lines are c+jp, 0<=j<=22, 0<=c<=18 integers.
    points = sorted({Q(i, j) for i in range(19) for j in range(1, 23)} | {Q(19)})
    free_disclosure = [tag[2] for tag in set(REPORT.values())]
    for p in points:
        costs = [minimax(menu, p) for menu in choices]
        assert min(costs) == costs[0] == value(IDEAL, p)
        assert 0 <= min(costs) - minimax(free_disclosure, p) <= 2
    assert (minimax(free_disclosure, 2), value(IDEAL, 2), value(PHYSICAL, 2)) == (20, 22, 24)
    print('PASS p=2: free disclosure 20, arbitrary binary predicates 22, physical probes 24.')
    print('PASS four menus and', len(points), 'rational checks covering all nonnegative prices.')
    for left, c, k in IDEAL:
        print('from', left, 'ideal cost', f'{c}+{k}p')
    for curve in (IDEAL, PHYSICAL):
        for (l, c, k), (r, a, b) in zip(curve, curve[1:]):
            assert l < r and c+k*r == a+b*r
    gaps = {p: value(PHYSICAL, p) - value(IDEAL, p)
            for p, _, _ in IDEAL + PHYSICAL}
    assert min(gaps.values()) == 0 and all(gaps[p] > 0 for p in gaps if p > 0)
    assert gaps[15] == 19 and all(gaps[p] < 19 for p in gaps if p != 15)
    assert IDEAL[-1][-1] == PHYSICAL[-1][-1] and gaps[31] == 12
    print('PASS physical minus ideal cost: unique maximum 19 at p=15; 12 for p>=31.')
