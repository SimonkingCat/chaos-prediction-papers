"""Finite advice counts and returned paths. Python 3.10+, standard library.

History i corresponds to bit i of a subset or probe mask. tasks[j][i] is
a bit set of acceptable actions for request j at history i. The encoder
sees the history but does not know which request will arrive. The decoder
knows the request and the message before making adaptive probes.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from math import inf


def _nat(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")
    return n


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _blocks(s):
    """All possible first blocks, removing ambiguity in partition order."""
    low = s & -s
    rest = s ^ low
    part = rest
    while True:
        yield low | part
        if not part:
            return
        part = (part - 1) & rest


class Transfer:
    def __init__(self, tasks, probes):
        self.tasks = tuple(tuple(_nat(a) for a in task) for task in tasks)
        if not self.tasks or not self.tasks[0]:
            raise ValueError("nonempty tasks and histories required")
        self.n = len(self.tasks[0])
        if any(len(task) != self.n for task in self.tasks):
            raise ValueError("different history counts")
        self.full = (1 << self.n) - 1
        self.probes = tuple(self._mask(x) for x in probes)
        self.layers = tuple(self._layer(task) for task in self.tasks)
        self.worst = tuple(map(max, zip(*self.layers)))

    def _mask(self, x):
        if _nat(x) > self.full:
            raise ValueError("history outside universe")
        return x

    def _layer(self, task):
        common = [-1]
        depth = [0]
        for s in range(1, self.full + 1):
            low = s & -s
            common.append(common[s ^ low] & task[low.bit_length() - 1])
            if common[s]:
                depth.append(0)
                continue
            best = inf
            for mask in self.probes:
                left = s & mask
                if left and left != s:
                    best = min(best, 1 + max(depth[left], depth[s ^ left]))
            depth.append(best)
        return tuple(depth)

    def depth(self, mask=None):
        return self.worst[self.full if mask is None else self._mask(mask)]

    def advised(self, labels):
        """An arbitrary fixed encoder, specified by a hashable label per row."""
        labels = tuple(labels)
        if len(labels) != self.n:
            raise ValueError("expected one label per row")
        cells = defaultdict(int)
        for i, label in enumerate(labels):
            cells[label] |= 1 << i
        return max(map(self.depth, cells.values()))

    def edges(self, d):
        """Minimal sets hard for at least one request, after taking the union."""
        _nat(d)
        return tuple(s for s, cost in enumerate(self.worst) if cost > d
                     and all(self.worst[s ^ bit] <= d for bit in _bits(s)))

    def poly(self, d):
        """Monomial coefficients in q via inclusion-exclusion, constant first.

        A partition is represented by the minimum row number of each class.
        Merge classes incident to a chosen edge. After each edge, combine
        weights on equal partitions, so opposite signs can cancel early.
        """
        weights = {tuple(range(self.n)): 1}
        for edge in self.edges(d):
            indices = tuple(bit.bit_length()-1 for bit in _bits(edge))
            nxt = defaultdict(int, weights)
            for roots, weight in weights.items():
                group = {roots[i] for i in indices}
                parent = min(group)
                merged = tuple(parent if x in group else x for x in roots)
                nxt[merged] -= weight
            weights = {p: w for p, w in nxt.items() if w}
        out = [0] * (self.n + 1)
        for roots, weight in weights.items():
            out[len(set(roots))] += weight
        return tuple(out)

    def parts(self, d):
        """Falling-factorial coefficients, directly from all easy subsets."""
        _nat(d)
        table = [(1,)]
        for s in range(1, self.full + 1):
            counts = [0] * (1 + s.bit_count())
            for block in _blocks(s):
                if self.worst[block] <= d:
                    for k, v in enumerate(table[s ^ block]):
                        counts[k+1] += v
            table.append(tuple(counts))
        return table[-1]

    def count(self, d, q):
        """Number of valid maps to q labeled messages, unused labels allowed."""
        _nat(q)
        ans, falling = 0, 1
        for k, coefficient in enumerate(self.parts(d)):
            ans += coefficient * falling
            falling *= q-k
        return ans

    def determinant(self, d):
        """Exact sparse expansion of det(I-zT-uE) on up to 16 subset states.

        Keys are (z-degree, u-degree). Permutations are built row by row;
        signs count inversions among selected column indices. No evaluation
        of z or u, path recurrence, or division in a finite field is used.
        """
        _nat(d)
        if self.n > 4:
            raise ValueError("direct determinant audit limited to four histories")
        accum = {(0, 0, 0): 1}  # previously used columns, z power, u power
        for s in range(self.full + 1):
            row = [(s, 0, 0, 1)]
            if s == 0:
                row.append((self.full, 0, 1, -1))
            else:
                for r in range(s):
                    if r & ~s or r & (s & -s):
                        continue
                    if self.worst[s ^ r] <= d:
                        row.append((r, 1, 0, -1))
            nxt = defaultdict(int)
            for (used, z, u), w in accum.items():
                for col, dz, du, c in row:
                    if (used >> col) & 1:
                        continue
                    sign = -1 if (used >> (col+1)).bit_count() % 2 else 1
                    nxt[used | (1 << col), z+dz, u+du] += sign*c*w
            accum = nxt
        return {(z,u): v for (_,z,u),v in accum.items() if v}


def lengths(r, probes):
    """Minimum number of supplied affine probes for each xor, ignoring offsets."""
    size = 1 << _nat(r)
    cost = [0] + [inf] * (size - 1)
    for w in probes:
        if _nat(w) >= size:
            raise ValueError("unknown probe coordinate")
        cost = [min(c, 1 + cost[v ^ w]) for v, c in enumerate(cost)]
    return tuple(cost)


def affine_one(r, probes, targets):
    """Optimal depth and all optimal linear forms for one unrestricted bit.

    Inputs range over a complete latent cube of dimension r. Each probe and
    target is a mask of latent coordinates to xor. Known offsets are free.
    """
    cost = lengths(r, probes)
    targets = tuple(_nat(s) for s in targets)
    if not targets or max(targets) >= len(cost):
        raise ValueError("empty or out-of-range target family")
    score = [max(min(cost[s], cost[s ^ v]) for s in targets) for v in range(len(cost))]
    best = min(score)
    return best, tuple(v for v, d in enumerate(score) if d == best)


def _audit(t, d):
    """Compare ordinary and falling bases coefficient by coefficient."""
    expected = t.poly(d)
    parts = t.parts(d)
    actual = [0] * (t.n + 1)
    term = [1]
    for k, a in enumerate(parts):
        for i, b in enumerate(term):
            actual[i] += a*b
        term = [b - k*c for b, c in zip([0] + term, term + [0])]
    assert tuple(actual) == expected
    if t.n <= 4:
        det = {(0, 0): 1}
        det.update({(k, 1): -v for k, v in enumerate(parts) if v})
        assert t.determinant(d) == det


def _truth(r, v):
    return sum(1 << i for i in range(1 << r) if (i & v).bit_count() & 1)


def _answers(n, y):
    return tuple(1 << ((y >> i) & 1) for i in range(n))


def _verify_affine():
    r, n = 3, 8
    full = (1 << n)-1
    chars = tuple(_truth(r, v) for v in range(n))
    support = [tuple(v for v, chi in enumerate(chars) if (h ^ chi).bit_count() != n//2)
               for h in range(full+1)]
    pairs, families = 0, 0
    for subset in range(1 << (n-1)):
        probes = tuple(w for w in range(1, n) if subset & (1 << (w-1)))
        cost = lengths(r, probes)
        t = Transfer([_answers(n, s) for s in chars], [chars[w] for w in probes])
        # For each possible stored truth table, the same linear summary
        # must work across all requests. Check every nonzero frequency.
        full_formula = subset in (0, 3, 7, 11, 127)
        if full_formula:
            extra = Transfer([_answers(n, z) for z in range(full+1)], t.probes)
        for s, layer in enumerate(t.layers):
            assert layer[-1] == cost[s]
            for h, frequencies in enumerate(support):
                got = max(layer[h], layer[full ^ h])
                assert frequencies
                for v in frequencies:
                    assert got >= min(cost[s], cost[s ^ v])
                if full_formula:
                    assert got == min(cost[s], extra.layers[chars[s] ^ h][-1])
                pairs += 1
        for family in range(1, 1 << (n-1)):
            requests = [s for s in range(1, n) if family & (1 << (s-1))]
            best, choices = affine_one(r, probes, requests)
            scores = tuple(max(max(t.layers[s][h], t.layers[s][full ^ h]) for s in requests)
                           for h in chars)
            assert best == min(scores)
            assert choices == tuple(v for v, val in enumerate(scores) if val == best)
            families += 1
    print("PASS affine: all 128 probe subsets,", pairs, "request/bit cases,",
          families, "nonempty families across those subsets")


def _verify_nonlinear():
    """Three raw x bits, two raw z bits, all 16 common Boolean functions.
    Visit only reachable restrictions of 32 rows, not the entire power set.
    """
    full = (1 << 32) - 1
    probes = [_truth(5, 1 << i) for i in range(5)]

    @cache
    def exact(y, s):
        if (s & y) in (0, s):
            return 0
        return 1 + min(max(exact(y, s & m), exact(y, s & ~m))
                       for m in probes if (s & m) not in (0, s))

    for g in range(16):
        common = sum(1 << i for i in range(32) if g >> (i >> 3) & 1)
        jobs = [common ^ _truth(5, v) for v in (3, 5, 6)]
        hint = common ^ _truth(5, 7)
        base = max(exact(y, full) for y in jobs)
        assert base == exact(common, full) + 2
        assert len(set(jobs)) == 3
        assert max(exact(y, cell) for y in jobs for cell in (hint, full ^ hint)) == 1
        assert exact(hint, full) == base + 1
        if g == 8:  # z1 AND z2
            assert base == 4
    print("PASS nonlinear: 16 common functions on 32 histories, three future requests")


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    # Triple conflict: every pair has an allowed common action.
    triple = Transfer([[3, 5, 6]], [])
    assert triple.edges(0) == (7,) and triple.poly(0) == (0, -1, 0, 1)
    assert triple.determinant(0) == {(0,0): 1, (2,1): -3, (3,1): -1}
    _audit(triple, 0)
    checked = 1
    for task in product(range(4), repeat=4):
        for probes in ((), (10, 12)):
            t = Transfer([task], probes)
            for d in range(3):
                _audit(t, d)
                assert t.count(d, 3) == sum(t.advised(f) <= d for f in product(range(3), repeat=4))
                checked += 1
    print("PASS marked bivariate determinants and two polynomial bases:", checked)
    a, b, c = [_truth(3, v) for v in (1, 2, 4)]
    mux = (a & c) | (b & ~a)
    m = Transfer([_answers(8, mux)], [a, b, c])
    u = Transfer([_answers(8, y) for y in (a ^ b, a ^ c, b ^ c)], [a, b, c])
    labels = lambda h: tuple(h >> i & 1 for i in range(8))
    assert m.depth() == u.depth() == 2
    assert [m.advised(labels(h)) for h in (b, a, mux)] == [2, 1, 0]
    assert [u.advised(labels(h)) for h in (a, b, c, a ^ b ^ c)] == [2, 2, 2, 1]
    assert affine_one(3, (1, 2, 4), (3, 5, 6)) == (1, (7,))
    for name, t, counts in (("mux", m, [2, 36, 256]), ("unknown", u, [0, 2, 256])):
        for d, count in enumerate(counts):
            _audit(t, d)
            assert count == t.count(d, 2) == sum(t.advised(labels(h)) <= d for h in range(256))
            print("PASS", name, "depth", d, "minimal edges", len(t.edges(d)),
                  "binary encoders", count)
    _verify_affine()
    _verify_nonlinear()


if __name__ == "__main__":
    main()
