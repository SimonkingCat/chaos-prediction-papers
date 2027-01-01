"""Lagged network checks, shortest paths and exact label lower bounds."""
from heapq import heappop, heappush
from itertools import combinations
from math import inf

if not __debug__:
    raise RuntimeError("Enable assertions")

A = ((1,0,3,0,0,2,2),
     (0,3,0,3,3,1,1),
     (1,1,3,3,0,0,0),
     (1,1,0,0,3,0,2),
     (0,2,1,3,0,1,0),
     (1,0,1,0,0,3,0),
     (2,1,3,0,3,0,1))
theta = (6,6,7,6,6,4,4)


def natural(x):
    return sum((sum(w for j, w in enumerate(row) if x >> j & 1) >= t) << i
               for i, (row, t) in enumerate(zip(A, theta)))


free = list(map(natural, range(128)))
prices = (0,3,5,8,2,6,4,1)
moves = tuple(zip((0,1,2,4,8,16,32,64), prices))


def step(x, d):
    if not d:
        return free[x]
    now = x & 127
    old = (x >> 7) & 3
    lag = (now >> 2 & 1) | (now >> 3 & 2)
    signals = (now & ~20) | ((old & 1) << 2) | ((old & 2) << 3)
    return free[signals] | (((x >> 9) | (lag << (2*d-2))) << 7)


def word(d):
    if d == 2:
        return [5,5,2,3,6,4,4,3,4,6,4,4,0,0,3,0]
    n = d+1
    return [5,5]+[3]*(n-3)+[2,3,6]+[4]*n+[0]*(n-3)+[3,0,3,0]


def lag_checks():
    for d in range(2, 33):
        x = 0
        for a in word(d):
            x = step(x, d) | moves[a][0]
        assert x == 2**(7+2*d)-1
        assert sum(prices[a] for a in word(d)) == (59 if d == 2 else 10*(d+1)+21)
    for d, target in enumerate((inf, inf, 59, 61, 71, 81, 91, 101)):
        goal = 2**(7+2*d)-1
        dist = [target]*(goal+1)
        dist[0] = 0
        queue = [(0,0)]
        while queue:
            c, x = heappop(queue)
            if dist[x] != c:
                continue
            y = step(x, d)
            for mask, fee in moves:
                if dist[y | mask] > c+fee:
                    dist[y | mask] = c+fee
                    heappush(queue, (c+fee, y | mask))
        assert dist[goal] == target
        count = 0
        for x, c in enumerate(dist):
            if c < target:
                count += 1
                y = step(x, d)
                assert all(dist[y | a] <= c+w for a, w in moves)
        if d < 2:
            assert count == (8,44)[d]
        print("lag", d, "states below bound", count, "optimum", target)


def summaries():
    F = [step(x, 1) for x in range(512)]
    assert len(set(F)) == 152
    V = [inf]*511+[0]
    while True:
        updated = [min(V[x], min(c+V[y | a] for a, c in moves)) for x,y in enumerate(F)]
        if updated == V:
            break
        V = updated
    Q = []
    for x in range(512):
        y = x
        loss = inf
        for t in range(1024):
            if V[y] == inf:
                loss = min(loss, t)
            y = F[y]
        assert F[F[y]] == y
        Q.append((y & 127, F[y] & 127, loss, V[x]))
    def best(s):
        x = 511 ^ s
        return {j for j, (a,c) in enumerate(moves) if V[x] == V[F[x] | a]+c}
    assert best(3) == {4} and best(24) == {0,3}
    for r, soon, masks in ((1,8,{8}), (2,3,{3,24,72,80})):
        group = [s for s in range(128) if s.bit_count()==r]
        assert min(Q[511 ^ s][2] for s in group) == soon
        assert {s for s in group if Q[511 ^ s][2] == soon} == masks
    for tail, minimum in ((True, [49]), (False, [16])):
        good = []
        for mask in range(128):
            history = {}
            for x in range(384,512):
                key = tuple(y & mask for y in (x,F[x],F[F[x]]))
                goal = Q[x][:2] if tail else Q[x][:2] == (0,0)
                if history.setdefault(key,goal) != goal:
                    break
            else:
                good.append(mask)
        assert [m for m in good if m.bit_count()==min(t.bit_count() for t in good)] == minimum
    def codes(keys):
        labels = {}
        return [labels.setdefault(y, len(labels)) for y in keys]
    for alphabet in (moves[:1], moves):
        h = codes(Q)
        trace = [len(set(h))]
        while True:
            refined = codes((h[x], tuple(h[y | a] for a, c in alphabet)) for x,y in enumerate(F))
            if refined == h:
                break
            h = refined
            trace.append(len(set(h)))
        assert trace == ([78,100,103] if len(alphabet)==1 else [78,130])
        assert [len({h[511 ^ s] for s in range(128) if s.bit_count() <= k}) for k in (2,7)] == (
            [23,64] if len(alphabet)==1 else [23,75])
        print("classes", len(alphabet), trace)
    for cap, expected in ((2, (310,101)), (7,(359,116))):
        S = {511 ^ s for s in range(128) if s.bit_count() <= cap}
        if cap == 2:
            assert codes((Q[x], V[F[x]] > V[x]) for x in sorted(S)) == codes(h[x] for x in sorted(S))
        while True:
            new = S | {F[x] | a for x in S for a,c in moves}
            if new == S:
                break
            S = new
        assert (len(S), len({h[x] for x in S})) == expected
    assert Q[511^3] == Q[511^24] == (0,0,3,12)
    assert V[F[511^3]] == 20 and V[F[511^24]] == 12
    return [Q[511 ^ s] for s in range(128)], [h[511 ^ s] for s in range(128)]


lag_checks()
def persistent(labels, domain):
    """All disjoint equalities surviving every admissible common extension."""
    return {(a, b) for a, b in combinations(sorted(domain), 2)
            if not a & b and all(labels[a | c] == labels[b | c]
                                 for c in domain if not c & (a | b)
                                 and (a | c) in domain and (b | c) in domain)}


def sparse_search(peak):
    """Relax the named relation to at most one pair-pair collision anywhere."""
    nodes = 0

    def visit(w, sums, used):
        nonlocal nodes
        nodes += 1
        k = len(w)
        if k == 7:
            return w
        # The sixth weight is at most (peak-1)//2, and the seventh
        # has to fit alongside it. Sorted positive weights are distinct.
        stop = (peak - 1) // 2 - (5 - k) if k < 6 else peak - w[-1]
        for z in range(w[-1] + 1 if w else 1, stop + 1):
            if z in sums:
                continue
            pairs = {x + z for x in w}
            hits = pairs & sums
            if len(hits) + int(used) > 1:
                continue
            result = visit(w + (z,), sums | pairs | {z}, used or bool(hits))
            if result is not None:
                return result
        return None

    result = visit((), {0}, False)
    return result, nodes


def full_search(peak):
    """Bit j of sums records attainability of reading j by a prefix subset."""
    nodes = 0

    def visit(w, sums, total, used):
        nonlocal nodes
        nodes += 1
        remaining = 7 - len(w)
        if not remaining:
            return w
        stop = (peak - total - remaining * (remaining - 1) // 2) // remaining
        for z in range(w[-1] + 1 if w else 1, stop + 1):
            shifted = sums << z
            overlap = sums & shifted
            if overlap:
                # A new disjoint relation must contain z. Its first appearance
                # creates exactly one overlap per subset of the unused indices.
                if used or len(w) < 3 or overlap.bit_count() != 1 << (len(w) - 3):
                    continue
                if not any(z + t == x + y for t in w for x, y in combinations(w, 2)):
                    continue
            result = visit(w + (z,), sums | shifted, total + z, used or bool(overlap))
            if result is not None:
                return result
        return None

    result = visit((), 1, 0, False)
    return result, nodes


def witness(weights, domain, labels, peak):
    """Build the exact decoder on reachable readings, including zero."""
    decoder = {}
    readings = {}
    for s in sorted(domain):
        r = sum(w for i, w in enumerate(weights) if (s >> i) & 1)
        assert decoder.setdefault(r, labels[s]) == labels[s]
        readings.setdefault(r, []).append(s)
    assert max(decoder) == peak
    return {r: group for r, group in readings.items() if len(group) > 1}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    answer, code = summaries()
    full = set(range(128))
    sparse = {s for s in full if s.bit_count() <= 2}
    # Masks 3, 24, 72 represent groups {1,2}, {4,5}, {4,7}.
    for labels, sizes in ((answer, (21, 53)), (code, (23, 75))):
        assert (len({labels[s] for s in sparse}), len(set(labels))) == sizes
        allowed = {(3, 72), (3, 24)} if labels is answer else {(3, 72)}
        assert persistent(labels, sparse) == allowed
        assert persistent(labels, full) == {(3, 72)}
        assert witness((4, 8, 2, 1, 16, 21, 11), sparse, labels, 37) == {12: [3, 72]}
        assert witness((1, 2, 4, 8, 16, 32, 64), full, labels, 127) == {}
    small = sparse_search(36)
    large = full_search(126)
    assert small == (None, 2238)
    assert large == (None, 24852)
    print("PASS scalar OFF peaks for Q and h: 37 (<=2 failures), 127 (all subsets);",
          "lower-bound DFS nodes", small[1], large[1])


if __name__ == "__main__":
    main()
