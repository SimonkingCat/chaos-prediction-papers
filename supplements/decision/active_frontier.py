#!/usr/bin/env python3
"""Exact, deterministic decisions for the 29 initial shocks of paper 16.

Run python3 -B active_frontier.py, optionally with --trees FILE to export
every upper-bound decision tree and its terminal reports as JSON. Standard
library only. In each tree 0..7 are actions prior to a read or stop. 'now'
reads the indicated physical site immediately; 'slow' returns its CURRENT
bit after one compulsory free update. Children are ordered by response 0, 1.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from math import ceil, floor, inf
import json

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Reproduce the network in SimonkingCat, Forecasting While Intervening
# in a Delayed Threshold Network (16-active, 1 Jan 2027).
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

GOAL = 511
ACTION = (0, 1, 2, 4, 8, 16, 32, 64)
STARTS = tuple(GOAL ^ i for i in range(128) if i.bit_count() <= 2)
F = tuple(sum(int(sum(w * ((x >> j) & 1) for j, w in enumerate(row)) >= t) << i
              for i, (row, t) in enumerate(zip(A, theta))) for x in range(512))
assert len(STARTS) == 29 and F[GOAL] == GOAL and min(map(min, A)) >= 0


def full_information():
    """V(x) and an optimal complete word, including free waits."""
    edges = [[] for _ in F]
    for x, y in enumerate(F):
        for j, mask in enumerate(ACTION):
            edges[y | mask].append((x, j))
    V = [inf] * 512
    words = [None] * 512
    V[GOAL], words[GOAL] = 0, ()
    todo = [(0, GOAL)]
    while todo:
        v, y = heappop(todo)
        if v != V[y]:
            continue
        for x, j in edges[y]:
            if v + price[j] < V[x]:
                V[x] = v + price[j]
                words[x] = (j,) + words[y]
                heappush(todo, (V[x], x))
    # Bellman inequalities plus reaching words certify exact values.
    for x, v in enumerate(V):
        assert all(v <= c + V[F[x] | a] for c, a in zip(price, ACTION))
        if v < inf:
            z = x
            for j in words[x]:
                z = F[z] | ACTION[j]
            assert z == GOAL and v == sum(price[j] for j in words[x])
    return V, words


V, WORDS = full_information()


def original(x):
    y, loss = x, inf
    for t in range(1024):
        if V[y] == inf:
            loss = min(loss, t)
        y = F[y]
    assert F[F[y]] == y
    return ((y & 127, F[y] & 127), loss, V[x])


REPORT = {x: original(x) for x in STARTS}
assert len(set(REPORT.values())) == 21 and max(V[x] for x in STARTS) == 18
assert all(V[x] % 2 == 0 for x in STARTS)


def label(x, fields):
    return tuple(v for name, v in zip('FLC', REPORT[x]) if name in fields)


class Experiment:
    """Exact discrete fields, optionally plus a real estimate of original C."""

    def __init__(self, fields, eps=None):
        self.fields, self.eps = fields, eps
        self.start = self.pack((x, label(x, fields),
                                V[x] if eps is not None else 0,
                                V[x] if eps is not None else 0) for x in STARTS)
        assert self.start

    def pack(self, rows):
        """Coalesce only equal current states. Keep all output constraints."""
        groups = {}
        for x, tag, lo, hi in rows:
            if V[x] == inf:
                return ()
            if x in groups:
                t, a, b = groups[x]
                if tag != t:
                    return ()
                lo, hi = min(lo, a), max(hi, b)
            if self.eps is not None and hi - lo > 2 * self.eps:
                return ()
            groups[x] = tag, lo, hi
        # All later queries use only equality of tags, not their names.
        names = {}
        return tuple((x, names.setdefault(t, len(names)), lo, hi)
                     for x, (t, lo, hi) in sorted(groups.items()))

    def compatible(self, H):
        return (all(t == 0 for x, t, a, b in H)
                and (self.eps is None or
                     max(row[3] for row in H) - min(row[2] for row in H) <= 2 * self.eps))

    def update(self, H, j):
        return self.pack((F[x] | ACTION[j], t, lo, hi) for x, t, lo, hi in H)

    @cache
    def edges(self, H):
        cuts = []
        for j in range(7):
            a = self.pack(r for r in H if not (r[0] >> j & 1))
            if not a or len(a) == len(H):
                continue
            b = self.pack(r for r in H if r[0] >> j & 1)
            cuts.append((j + 1, a, b))
        cuts.sort(key=lambda row: max(len(row[1]), len(row[2])))
        return cuts, tuple(self.update(H, j) for j in range(8))

    @staticmethod
    def fits(H, caps):
        if not H or not caps:
            return False
        # Each distinct exact label needs at least one leaf. Select the
        # scenario of largest remaining V per label. Its suffix must end
        # by its last affordable extra read. Its Kraft weight is at least
        # 2**(-last); apply the prefix bound in integer units.
        high = {}
        for x, t, a, b in H:
            if V[x] > caps[0]:
                return False
            high[t] = max(high.get(t, 0), V[x])
        if len(high) == 1:
            return True
        room = 1 << (len(caps) - 1)
        depth = 0
        for v in sorted(high.values(), reverse=True):
            while depth + 1 < len(caps) and v <= caps[depth + 1]:
                depth += 1
            room -= 1 << (len(caps) - depth - 1)
            if room < 0:
                return False
        return True

    def solve(self, caps, instant=None):
        """caps[n] limits interventions on any path using n total probes.
        instant=None: all probes immediate. Integer: at most that many
        immediate, plus slow probes, within the same overall count.
        """
        assert caps and all(a >= b for a, b in zip(caps, caps[1:])) and caps[-1] >= 0

        @cache
        def rec(H, limits, left):
            seen = set()
            while H not in seen and self.fits(H, limits):
                wait = (0,) * len(seen)
                seen.add(H)
                x = H[0][0]
                if self.compatible(H) and all(row[0] & x == x for row in H):
                    # By monotonicity, a shortest word from the least
                    # current state works from every current state.
                    return wait + WORDS[x] + (('stop',),)
                cuts, successors = self.edges(H)
                if len(limits) > 1:
                    tails = limits[1:]
                    for j, a, b in cuts:
                        for kind in (('now',) if left is None else
                                     ('now', 'slow') if left > 0 else ('slow',)):
                            if kind == 'slow':
                                lo, hi = self.update(a, 0), self.update(b, 0)
                                tokens = left
                            else:
                                lo, hi = a, b
                                tokens = None if left is None else left - 1
                            if not self.fits(lo, tails) or not self.fits(hi, tails):
                                continue
                            u = rec(lo, tails, tokens)
                            if u:
                                v = rec(hi, tails, tokens)
                                if v:
                                    return wait + ((kind, j, u, v),)
                for j in range(1, 8):
                    c = price[j]
                    if c > limits[0] or not successors[j]:
                        continue
                    after = tuple(b - c for b in limits if b >= c)
                    u = rec(successors[j], after, left)
                    if u:
                        return wait + (j,) + u
                H = successors[0]
            return None

        out = rec(self.start, caps, instant)
        rec.cache_clear()
        return out

    def impossible_slow(self, horizon):
        """Reject even when safe unresolved depth-horizon nodes win."""
        @cache
        def lucky(H, d):
            if not H:
                return False
            if d == 0 or self.compatible(H):
                return True
            cuts, successors = self.edges(H)
            if any(lucky(S, d-1) for S in successors):
                return True
            return any(lucky(self.update(a, 0), d-1) and lucky(self.update(b, 0), d-1)
                       for j, a, b in cuts)

        out = not lucky(self.start, horizon)
        lucky.cache_clear()
        return out

    def tail_possible(self):
        """Relaxed test for depth <=5 and payment <=17 at depth exactly 5."""
        assert self.fields == 'FLC' and self.eps is None

        @cache
        def lucky(H, r, b):
            seen = set()
            while H and H not in seen:
                seen.add(H)
                high = {}
                for x, t, lo, hi in H:
                    high[t] = max(high.get(t, 0), V[x])
                # A label needing > b must finish strictly before maximal
                # depth on its hardest member, consuming at least two slots.
                if len(high) + sum(v > b for v in high.values()) > (1 << r):
                    return False
                if not r or len(high) <= (1 << (r - 1)):
                    return True  # grant this entire subtree for free
                assert b >= 0
                cuts, successors = self.edges(H)
                for j, u, v in cuts:
                    if lucky(u, r-1, b) and lucky(v, r-1, b):
                        return True
                if any(lucky(successors[j], r, b-price[j]) for j in range(1, 8)):
                    return True
                H = successors[0]
            return False

        out = lucky(self.start, 5, 17)
        lucky.cache_clear()
        return out


def forward(x, j):
    """Separate physical replay. Direct equations, no compiled F table."""
    a, b, c, d, e, f, g, h, i = ((x >> k) & 1 for k in range(9))
    nxt = (a + 2*f + 2*g + 3*h >= 6, 3*b + 3*d + f + g + 3*i >= 6,
           a + b + 3*d + 3*h >= 7, a + b + 2*g + 3*i >= 6,
           2*b + 3*d + f + h >= 6, a + 3*f + h >= 4,
           2*a + b + g + 3*h + 3*i >= 4, c, e)
    return sum((1 << k) for k, bit in enumerate(nxt) if bit or k+1 == j)


def replay(game, tree, caps, instant):
    """All decisions are made from observed bits alone. Reconstruct reports."""
    assert tree
    groups = defaultdict(list)
    prof = {}
    for s in STARTS:
        x, path, spent, fast, branch = s, '', 0, 0, tree
        while True:
            for j in branch[:-1]:
                assert 0 <= j <= 7
                x, spent = forward(x, j), spent + price[j]
            op, *args = branch[-1]
            if op == 'stop':
                assert not args and x == GOAL
                break
            j, lo, hi = args
            assert 1 <= j <= 7
            bit = (x >> (j - 1)) & 1
            if op == 'now':
                fast += 1
            else:
                assert op == 'slow' and instant is not None
                x = forward(x, 0)
            path += str(bit)
            branch = (lo, hi)[bit]
        assert instant is None or fast <= instant
        groups[path].append(s)
        assert len(path) < len(caps) and spent <= caps[len(path)]
        prof[len(path)] = max(prof.get(len(path), 0), spent)
    reports = {}
    for path, starts in groups.items():
        tags = {label(x, game.fields) for x in starts}
        assert len(tags) == 1
        reports[path] = {n: ('infinity' if z == inf else z)
                         for n, z in zip(game.fields, tags.pop())}
        if game.eps is not None:
            costs = [V[x] for x in starts]
            center = (min(costs) + max(costs)) // 2
            assert all(abs(center - c) <= game.eps for c in costs)
            reports[path]['estimate'] = center
    return dict(sorted(prof.items())), reports


TREES = {}


def certificate(name, game, caps, instant=None):
    w = game.solve(caps, instant)
    assert w, name
    profile, reports = replay(game, w, caps, instant)
    TREES[name] = dict(fields=game.fields, eps=game.eps, instant=instant, caps=caps,
                       tree=w, reports=reports, profile=profile)
    return profile


def bands(game, pieces):
    """Uniform upper & lower payment caps. All endpoints are exact."""
    for n, (l, c, k) in enumerate(pieces):
        r = pieces[n+1][0] if n+1 < len(pieces) else None
        tag = game.fields or 'rescue'
        if r is None:
            # A witness with at most k reads covers this ray, since each
            # of its cost lines grows at slope <= k. See tail lower proof.
            up = tuple(floor(c+(k-i)*l) for i in range(k+1))
            if tag == 'FLC':
                assert (l, c, k) == (31, 18, 5) and not game.tail_possible()
            else:
                # p>=10 and optimum 36. Stronger: same rejection holds
                # at 10, and the objective is nondecreasing.
                assert (l, c, k) == (10, 36, 0)
                assert not game.solve((35, 25, 15, 5))
        else:
            assert c + k*r == pieces[n+1][1] + pieces[n+1][2]*r
            lines = [(c+(k-i)*l, c+(k-i)*r) for i in range(29)]
            bounds = [floor(min(pair)) for pair in lines]
            failures = [ceil(max(pair))-1 for pair in lines]
            up = tuple(v for v in bounds if v >= 0)
            down = tuple(v for v in failures if v >= 0)
            assert not game.solve(down), (tag, l, 'strict improvement possible')
        prof = certificate(f'{tag}:p={l}', game, up)
        print(f'{tag} [{l},{r if r is not None else "inf"}] {c}+{k}p  {prof}')
    game.edges.cache_clear()


def latency(fields, eps, row):
    game = Experiment(fields, eps)
    name = fields or '-'
    if eps is not None:
        name += f'/e={eps}'
    for k, B in enumerate(row):
        if B == inf:
            assert k == 0 and game.impossible_slow(9)
            continue
        assert B >= 18  # maximum full information cost
        if B > 18:
            assert not game.solve((B-1,)*29, instant=k), (name, k, B)
        certificate(f'{name}:k={k}', game, (B,)*29, instant=k)
    print(f'{name:10s} {len(set(label(x, fields) for x in STARTS)):2d} tags  ',
          ' '.join(map(str, row)))
    game.edges.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trees', help='Export all verified policies to a new JSON file.')
    args = parser.parse_args()
    assert all(forward(x, j) == (F[x] | ACTION[j]) for x in range(512) for j in range(8))
    full = Experiment('FLC')
    for reads, budget in ((5, 30), (6, 18)):
        assert not full.solve((budget-1,)*(reads+1))
        certificate(f'FLC:r={reads}', full, (budget,)*(reads+1))
    print('Baseline first five/six immediate probes: max outlay 30/18.')
    print('Immediate probes at price p: exact minimax and read-count:control-cost profiles.')
    bands(full, [(0,18,2), (Fraction(3,2),12,6), (Fraction(10,3),22,3),
                 (4,10,6), (5,20,4), (Fraction(16,3),4,7), (8,20,5), (10,10,6),
                 (15,40,4), (18,22,5), (27,49,4), (31,18,5)])
    bands(Experiment(''), [(0,18,2), (6,24,1), (8,16,2), (10,36,0)])
    print('Mixed read latency: exact fields, exact tag count, B for k=0,1,2,3 instant reads.')
    for fields, row in (
        ('', (32,22,18,18)), ('F', (38,28,20,18)),
        ('L', (50,28,20,18)), ('FL', (50,30,22,18)),
        ('C', (inf,30,24,18)), ('FC', (inf,30,24,18)),
        ('LC', (inf,30,24,18)), ('FLC', (inf,30,24,18))):
        latency(fields, None, row)
    print('Mixed latency: add C to error e, exact tag count excludes C estimate.')
    # e=0 reproduces the exact C cases; e>=9 is vacuous since 0<=C<=18.
    for eps, row in enumerate(((53,30,20,18), (45,28,18,18), (38,26,18,18),
                              (36,22,18,18), (35,22,18,18), (32,22,18,18)), 1):
        latency('', eps, row)
    # All remaining tolerances follow by monotonicity from the e=6 row
    # and the rescue-only row, or from an adjacent equal certified pair.
    latency('FL', 2, (inf,30,24,18))
    latency('FL', 3, (50,30,22,18))
    print('PASS', len(TREES), 'policies x', len(STARTS), 'scenarios with physical replay.')
    print('PASS all lower tests, including depth-9 impossibility and unbounded-price tail.')
    if args.trees:
        with open(args.trees, 'x', encoding='utf-8') as dst:
            json.dump(TREES, dst, allow_nan=False, separators=(',', ':'))


if __name__ == '__main__':
    main()
