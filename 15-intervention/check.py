"""Independent integer verification of the threshold family. Python 3.10+."""
from heapq import heappush, heappop
from itertools import combinations
from math import inf

if not __debug__:
    raise RuntimeError("Enable assertions")


def ceildiv(a, b):
    return -(-a // b)


def optimum(D, l, k):
    if D == 0:
        return 0
    K = k-l
    g = max(ceildiv(D, K), ceildiv(D, l))

    def fee(h):
        b, r = divmod(D, h)
        return (h-r)*(l+b)**2 + r*(l+b+1)**2
    return min(fee(h) for h in (g, g-1) if h*K >= D)


def stations(R, l, H):
    B = sum(ceildiv(len(range(j, R, l)), H) for j in range(l))
    return B + int(B*H == R)


def network(base, T, l, k):
    weights = base + [1]*T
    n, N, m = len(weights), sum(weights), sum(base)+l
    assert sum(sorted(weights, reverse=True)[:k]) < m
    goals = (1 << n)-1
    theta = [m]*len(base) + [min(N, N+l-j) for j in range(T)]
    price = list(range(1, 1+len(base))) + [2*j+1 for j in range(T)]
    moves = [(sum(1 << j for j in J), sum(price[j] for j in J))
             for a in range(k+1) for J in combinations(range(n), a)]
    z = [sum(w for j, w in enumerate(weights) if x >> j & 1) for x in range(1 << n)]
    free = [sum((a <= d) << j for j, a in enumerate(theta)) for d in z]
    rev = [[] for _ in z]
    for x, y in enumerate(free):
        for mask, c in moves:
            rev[y | mask].append((x, c))
    V = [inf]*len(z)
    V[goals] = 0
    queue = [(0, goals)]
    while queue:
        d, y = heappop(queue)
        if d == V[y]:
            for x, c in rev[y]:
                if d+c < V[x]:
                    V[x] = d+c
                    heappush(queue, (d+c, x))
    for x, a in enumerate(z):
        assert V[x] == (inf if a < m else optimum(N-a, l, k))
        y, t = x, 0
        while V[y] not in (0, inf):
            t, y = t+1, free[y]
            assert t <= N
        assert (inf if V[y] == 0 else t) == (inf if a == N else max(0, 1+(a-m)//l))
    assert len(set(V)) == N-m+2
    reps = [z.index(a) for a in [0]+list(range(m, N+1))]
    cover = [0]*n
    for H in range(1, T+2):
        reps = [free[x] for x in reps]
        for j in range(n):
            for i, (x, y) in enumerate(zip(reps, reps[1:])):
                if (x ^ y) >> j & 1:
                    cover[j] |= 1 << i
        best = {0: 0}
        for u in cover:
            for v, count in list(best.items()):
                best[v | u] = min(best.get(v | u, inf), count+1)
        assert best[(1 << (N-m+1))-1] == stations(N-m, l, H)
    return len(z)


def obstruction(n):
    masks = range(2**n)
    value = [max(x.bit_count()-1, 0) for x in masks]
    assert len(set(value)) == n
    while True:
        dictionary, finer = {}, []
        for x in masks:
            y = x if x.bit_count() > 1 else 0
            key = (value[x], value[y], tuple(value[y & ~(1 << j)] for j in range(n)))
            finer.append(dictionary.setdefault(key, len(dictionary)))
        if len(dictionary) == len(set(value)):
            assert len(dictionary) == 2**n-n
            return
        value = finer


count = 0
for l in range(1, 16):
    for k in range(l+1, l+23):
        cost = [0]
        for D in range(1, 301):
            cost.append(min(cost[D-q]+(l+q)**2 for q in range(1, min(D, k-l)+1)))
            assert cost[-1] == optimum(D, l, k) > cost[-2]
            count += 1
print("Balanced costs", count)
print("Full states", sum(network(*args) for args in (
    ([1, 3, 1], 4, 1, 2), ([2, 1, 1], 5, 2, 3),
    ([1, 3, 2], 6, 2, 4), ([1, 1, 1, 1], 6, 1, 4),
    ([1, 1, 1], 7, 3, 5))))
for n in range(2, 11):
    obstruction(n)
D, l, k, R = 100000, 100, 250, 599900
assert R+2 == 599902 and (R+1).bit_length() == 20
assert (R-D)//l+1 == 5000
for t in range(5000):
    assert optimum(D+t*l, l, k) == 40000000 + t*40000
assert [stations(R, l, h) for h in (1, 2, 3, 4, 100, 5999, 6000)] == [
    599901, 300000, 200000, 150000, 6000, 101, 100]
print("All checks passed")
