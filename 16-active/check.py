"""Integer certificate for the delayed network. Run with Python 3.10+."""
from functools import lru_cache
from math import inf
from heapq import heappush, heappop

if not __debug__:
    raise RuntimeError("Enable assertions")

A = [[1, 0, 0, 0, 0, 2, 2, 3, 0],
 [0, 3, 0, 3, 0, 1, 1, 0, 3],
 [1, 1, 0, 3, 0, 0, 0, 3, 0],
 [1, 1, 0, 0, 0, 0, 2, 0, 3],
 [0, 2, 0, 3, 0, 1, 0, 1, 0],
 [1, 0, 0, 0, 0, 3, 0, 1, 0],
 [2, 1, 0, 0, 0, 0, 1, 3, 3],
 [0, 0, 1, 0, 0, 0, 0, 0, 0],
 [0, 0, 0, 0, 1, 0, 0, 0, 0]]
price = [0, 3, 5, 8, 2, 6, 4, 1]
theta = [6, 6, 7, 6, 6, 4, 4, 1, 1]

# Each list consists of an optional action prefix and a read or done record.
trees = {
    'balanced': [['read', 6, [['read', 1, [['done', 115, [6, 0]]], [['read', 3, [['done', 80, [6, 3, 0]]], [['read', 5, [['done', 47, [0, 4, 6]]], [4, ['read', 5, [['read', 3, [['done', 109, [6, 4, 0, 3, 0]]], [['done', 110, [0, 4, 6]]]]], [['read', 1, [['done', 112, [6, 0]]], [['done', 116, [6]]]]]]]]]]]]], [['read', 2, [['read', 5, [['done', 56, [0, 4, 4]]], [['read', 7, [['done', 121, [4, 0, 4]]], [4, ['read', 3, [['read', 2, [['done', 123, [0, 4, 0, 3, 0, 4]]], [['done', 119, [0, 4, 0, 3, 0]]]]], [0, ['read', 1, [['done', 91, [0, 3, 0, 4]]], [['done', 125, [4]]]]]]]]]]], [['read', 3, [['read', 4, [['done', 90, [3, 3, 4]]], [['read', 5, [['done', 28, [0, 4, 0, 3, 0]]], [['read', 7, [['done', 94, [0, 3, 0, 4]]], [['done', 96, [0, 3, 0]]]]]]]]], [['read', 4, [['read', 5, [['done', 55, [3, 4, 4]]], [['read', 7, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['done', 124, [3, 0, 4]]]]]]], [['read', 5, [['read', 7, [['done', 58, [4, 4]]], [['done', 60, [0, 4]]]]], [['read', 7, [['done', 127, [4, 0]]], [['done', 129, [0]]]]]]]]]]]]]]],
    'fast': [['read', 2, [['read', 3, [['done', 91, [0, 3, 4]]], [['read', 5, [['done', 56, [0, 4, 4]]], [['read', 7, [['done', 121, [4, 0, 4]]], [4, ['read', 3, [['read', 2, [['done', 123, [0, 4, 0, 3, 0, 4]]], [['done', 119, [0, 4, 0, 3, 0]]]]], [['read', 6, [['done', 110, [0, 4, 6]]], [['done', 125, [0, 4]]]]]]]]]]]]], [['read', 6, [['read', 3, [['done', 80, [6, 3, 0]]], [['read', 5, [['done', 47, [0, 4, 6]]], [6, ['read', 1, [['read', 4, [['done', 112, [3, 0, 4]]], [['done', 115, [0]]]]], [['read', 3, [['done', 109, [0, 4, 0, 3, 0]]], [['done', 116, []]]]]]]]]]], [['read', 3, [['read', 4, [['done', 90, [3, 3, 4]]], [['read', 5, [['done', 28, [0, 4, 0, 3, 0]]], [['read', 7, [['done', 94, [0, 3, 0, 4]]], [['done', 96, [0, 3, 0]]]]]]]]], [['read', 4, [['read', 5, [['done', 55, [3, 4, 4]]], [['read', 7, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['done', 124, [3, 0, 4]]]]]]], [['read', 5, [['read', 7, [['done', 58, [4, 4]]], [['done', 60, [0, 4]]]]], [['read', 7, [['done', 127, [4, 0]]], [['done', 129, [0]]]]]]]]]]]]]]],
    'first1': [['read', 6, [['read', 1, [['done', 115, [6, 0]]], [['read', 3, [['done', 80, [6, 3, 0]]], [['read', 5, [['done', 47, [0, 4, 6]]], [0, ['read', 5, [['read', 3, [['done', 109, [6, 4, 0, 3, 0]]], [['done', 110, [0, 4, 6]]]]], [['read', 1, [['done', 112, [3, 6, 4]]], [['done', 116, [6]]]]]]]]]]]]], [['read', 2, [['read', 3, [['done', 91, [0, 3, 4]]], [['read', 5, [['done', 56, [0, 4, 4]]], [0, ['read', 3, [['read', 2, [['done', 123, [0, 4, 0, 3, 0, 4]]], [['done', 119, [3, 4, 0, 3, 0, 4]]]]], [['read', 4, [['done', 121, [3, 4, 4]]], [['done', 125, [0, 4]]]]]]]]]]], [['read', 3, [['read', 4, [['done', 90, [3, 3, 4]]], [['read', 5, [['done', 28, [0, 4, 0, 3, 0]]], [['read', 7, [['done', 94, [0, 3, 0, 4]]], [['done', 96, [0, 3, 0]]]]]]]]], [['read', 4, [['read', 5, [['done', 55, [3, 4, 4]]], [['read', 7, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['done', 124, [3, 0, 4]]]]]]], [['read', 5, [['read', 7, [['done', 58, [4, 4]]], [['done', 60, [0, 4]]]]], [['read', 7, [['done', 127, [4, 0]]], [['done', 129, [0]]]]]]]]]]]]]]],
    'first2': [['read', 6, [['read', 1, [['done', 115, [6, 0]]], [['read', 3, [['done', 80, [6, 3, 0]]], [['read', 5, [['done', 47, [0, 4, 6]]], [0, ['read', 5, [['read', 3, [['done', 109, [6, 4, 0, 3, 0]]], [['done', 110, [0, 4, 6]]]]], [['read', 1, [['done', 112, [3, 6, 4]]], [['done', 116, [6]]]]]]]]]]]]], [['read', 2, [['read', 1, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['read', 5, [['done', 56, [0, 4, 4]]], [0, 0, ['read', 3, [['read', 1, [['done', 91, [0, 3, 0, 4]]], [['done', 121, [4, 4, 0, 3, 0]]]]], [['read', 5, [['done', 123, [4, 0, 3, 0, 4]]], [['done', 125, [4]]]]]]]]]]], [['read', 3, [['read', 4, [['done', 90, [3, 3, 4]]], [['read', 5, [['done', 28, [0, 4, 0, 3, 0]]], [['read', 7, [['done', 94, [0, 3, 0, 4]]], [['done', 96, [0, 3, 0]]]]]]]]], [['read', 4, [['read', 5, [['done', 55, [3, 4, 4]]], [['read', 7, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['done', 124, [3, 0, 4]]]]]]], [['read', 5, [['read', 7, [['done', 58, [4, 4]]], [['done', 60, [0, 4]]]]], [['read', 7, [['done', 127, [4, 0]]], [['done', 129, [0]]]]]]]]]]]]]]],
    'five': [0, ['read', 5, [['read', 3, [0, ['read', 5, [['read', 3, [['done', 119, [4, 0, 3, 6, 4, 4, 0, 3, 0]]], [['done', 123, [4, 0, 3, 0, 4]]]]], [4, ['read', 5, [['read', 2, [['done', 55, [4, 4, 0, 3, 6, 4, 4, 0, 3, 0]]], [['done', 109, [6, 4, 0, 3, 6, 4]]]]], [['read', 6, [['done', 90, [3, 6, 4, 4, 0, 3, 0]]], [['done', 124, [0, 3, 0]]]]]]]]], [['read', 6, [['done', 110, [0, 4, 6]]], [1, ['read', 3, [['read', 5, [['done', 121, [4, 4, 0, 3, 0]]], [['done', 91, [0, 3, 0, 4]]]]], [['read', 4, [['done', 56, [4, 0, 4, 0, 3, 0, 4]]], [['done', 125, [4]]]]]]]]]]], [['read', 6, [['read', 1, [['read', 4, [['done', 112, [3, 6, 4]]], [['done', 115, [6, 0]]]]], [1, ['read', 3, [['done', 80, [6, 4, 0, 3, 0]]], [['read', 4, [['done', 47, [3, 0, 4, 6]]], [['done', 116, [6]]]]]]]]], [['read', 4, [4, ['read', 1, [['done', 94, [0, 4, 0, 3, 0]]], [['read', 2, [['done', 58, [0, 4, 0, 3, 0, 4]]], [['done', 127, [0, 4, 0, 3, 0]]]]]]], [1, ['read', 3, [['read', 4, [['done', 28, [3, 3, 4]]], [['done', 96, [0, 3, 0]]]]], [['read', 4, [['done', 60, [3, 0, 4]]], [['done', 129, []]]]]]]]]]]]],
    'full': [['read', 6, [['read', 1, [['done', 115, [6, 0]]], [['read', 2, [['done', 110, [0, 0, 4, 6]]], [['read', 3, [['done', 80, [6, 3, 0]]], [['read', 4, [['done', 109, [3, 0, 4, 6]]], [['read', 5, [['done', 47, [0, 4, 6]]], [['read', 7, [['done', 112, [4, 6, 0]]], [['done', 116, [6]]]]]]]]]]]]]]], [['read', 2, [['read', 1, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['read', 3, [['done', 91, [0, 3, 4]]], [['read', 4, [['done', 123, [3, 0, 4, 4]]], [['read', 5, [['done', 56, [0, 4, 4]]], [['read', 7, [['done', 121, [4, 0, 4]]], [['done', 125, [0, 0, 4]]]]]]]]]]]]], [['read', 3, [['read', 4, [['done', 90, [3, 3, 4]]], [['read', 5, [['done', 28, [0, 4, 0, 3, 0]]], [['read', 7, [['done', 94, [0, 3, 0, 4]]], [['done', 96, [0, 3, 0]]]]]]]]], [['read', 4, [['read', 5, [['done', 55, [3, 4, 4]]], [['read', 7, [['done', 119, [4, 0, 4, 0, 3, 0]]], [['done', 124, [3, 0, 4]]]]]]], [['read', 5, [['read', 7, [['done', 58, [4, 4]]], [['done', 60, [0, 4]]]]], [['read', 7, [['done', 127, [4, 0]]], [['done', 129, [0]]]]]]]]]]]]]]],
    'rescue0': [['done', 0, [5, 5, 3, 6, 4, 4, 0, 3, 0]]],
    'rescue1': [['read', 5, [['done', 0, [4, 4, 0, 3, 3, 4, 6]]], [['done', 0, [3, 6, 4, 4, 0, 3, 0]]]]],
    'rescue2': [['read', 3, [['read', 4, [['done', 0, [3, 3, 4]]], [['done', 0, [6, 4, 4, 4, 0, 3, 0]]]]], [['read', 5, [['done', 0, [4, 4, 4, 0, 3, 6]]], [['done', 0, [4, 6, 4, 0, 3, 0, 4]]]]]]],
}

GOAL = 511
actions = tuple([0] + [1 << j for j in range(7)])
initial = tuple(GOAL ^ s for s in range(128) if s.bit_count() <= 2)
F = [sum((sum(a for j, a in enumerate(row) if x >> j & 1) >= threshold) << i
         for i, (row, threshold) in enumerate(zip(A, theta))) for x in range(512)]
assert F[GOAL] == GOAL
reverse = [[] for _ in F]
for x, y in enumerate(F):
    for a, c in zip(actions, price):
        reverse[y | a].append((x, c))
V = [inf] * len(F)
V[GOAL] = 0
heap = [(0, GOAL)]
while heap:
    d, y = heappop(heap)
    if d == V[y]:
        for x, c in reverse[y]:
            if V[x] > d + c:
                V[x] = d + c
                heappush(heap, (V[x], x))


def label(x):
    y, loss = x, inf
    for t in range(1024):
        if V[y] == inf:
            loss = min(loss, t)
        y = F[y]
    assert F[F[y]] == y
    return (y & 127, F[y] & 127, loss, V[x])


Q = list(map(label, range(512)))
assert len(initial) == 29 and len({Q[x] for x in initial}) == 21
assert max(V[x] for x in initial) == V[GOAL ^ 12] == 18


def replay(name):
    reports, results = {}, []
    for x in initial:
        node, y, paid, day, bits = trees[name], x, 0, 0, ()
        while True:
            for j in node[:-1]:
                assert 0 <= j <= 7 and (not name.startswith("first") or j == 0)
                y, paid, day = F[y] | actions[j], paid + price[j], day + 1
            step = node[-1]
            if step[0] == "done":
                # A report is assigned by branch history, ignoring stored class IDs.
                if not name.startswith("rescue"):
                    assert reports.setdefault(bits, Q[x]) == Q[x]
                for j in step[2]:
                    assert 0 <= j <= 7
                    y, paid = F[y] | actions[j], paid + price[j]
                assert y == GOAL
                results.append((len(bits), paid, paid - V[x], day))
                break
            op, j, lo, hi = step
            assert op == "read" and 1 <= j <= 7
            b = y >> (j - 1) & 1
            bits += (b,)
            node = (lo, hi)[b]
    return tuple(map(max, zip(*results)))


expected = dict(five=(5, 30, 18, 3), fast=(6, 18, 8, 1), balanced=(6, 18, 2, 2),
                full=(7, 18, 0, 0), first1=(6, 20, 8, 1), first2=(6, 18, 8, 2),
                rescue0=(0, 36, 36, 0), rescue1=(1, 26, 24, 0), rescue2=(2, 18, 18, 0))
for name, target in expected.items():
    actual = replay(name)
    assert actual == target, (name, target, actual)
    print("Witness", name, actual)


def relaxation(reads, cap=inf, day=-1, regret=False, passive=False, rescue=False):
    # Each tuple keeps current state, original report and remaining personal cap.
    assert (day >= 0 or passive or cap < inf)

    @lru_cache(None)
    def possible(H, r, d):
        tags = {t for x, t, b in H}
        if len(tags) > 2**r:
            return False
        seen = set()
        while (H, d) not in seen:
            if any(V[x] == inf or V[x] > b for x, t, b in H):
                return False
            if len({(x, t) for x, t, b in H}) > len({x for x, t, b in H}):
                return False
            if (rescue and all(x == GOAL for x, t, b in H)) or (not rescue and len(tags) == 1):
                return True
            if r:
                for j in range(7):
                    low = tuple(z for z in H if not (z[0] >> j & 1))
                    high = tuple(z for z in H if z[0] >> j & 1)
                    if low and high and possible(low, r-1, d) and possible(high, r-1, d):
                        return True
            if d == 0:
                return False
            seen.add((H, d))
            d = max(-1, d-1)
            H = tuple((F[x], t, b) for x, t, b in H)
            if not passive:
                for a, c in zip(actions[1:], price[1:]):
                    if possible(tuple((x | a, t, b-c) for x, t, b in H), r, d):
                        return True
        return False

    start = tuple((x, None if rescue else Q[x], cap + (V[x] if regret else 0))
                  for x in initial)
    answer = possible(start, reads, day)
    size = possible.cache_info().currsize
    possible.cache_clear()
    return answer, size


for case in (dict(reads=5, cap=29), dict(reads=5, cap=17, regret=True),
             dict(reads=5, day=2), dict(reads=5, passive=True),
             dict(reads=6, day=0), dict(reads=6, cap=7, regret=True, day=1),
             dict(reads=6, cap=1, regret=True), dict(reads=6, passive=True, cap=7, regret=True),
             dict(reads=6, passive=True, day=1, cap=19),
             dict(reads=0, cap=35, rescue=True),
             dict(reads=1, cap=25, rescue=True)):
    answer, size = relaxation(**case)
    assert not answer, case
    print("Infeasible even with disclosure", case, size)
