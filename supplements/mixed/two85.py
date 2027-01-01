"""Full certificate for m=2. Compile the disk enumerator in a temporary directory."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

from faces85 import F, TOP, check_radii, table, up
from dot85 import weighted

TYPES = ((0, 0), (0, 53470), (1, 54000), (1, 89000), (1, 130000))
M = 10**6
CUT = 12566370
ROOT = Path(__file__).resolve().parent


def coarse():
    check_radii()
    assert CUT*F < 4*(TOP-1)*M
    alpha = [up(2*TOP*l, F) for _, l in TYPES]
    exact = table(TYPES)
    costs = {t: up(exact[tuple(sorted(t))], M) for t in product(range(5), repeat=3)}
    return alpha, costs


def profiles(alpha, costs):
    """a,b large degrees. h counts faces containing both."""
    assert alpha[0] == 0
    q0 = 61000
    assert 5*q0+30000 <= alpha[1] <= 6*q0-30000

    @lru_cache(None)
    def peak(t, q):
        return max(costs[t + u] - q*u.count(0)
                   for u in product(range(2), repeat=3-len(t)))

    for a in range(3, 30):
        for b in range(3, a+1):
            i, j = (max(2, min(4, d-4)) for d in (a, b))
            choices = set()
            for h in (0, 2):
                if a+b-h > 56:
                    continue
                groups = [((), 56-a-b+h), ((i,), a-h), ((j,), b-h), ((i, j), h)]

                def area(q, x, y):
                    n0 = a+b+y-x
                    return (alpha[i] + alpha[j] + (28-n0)*alpha[1] + q*(5*n0-x)
                            + sum(num*peak(t, q) for t, num in groups))

                limit = (area(q0, 0, 0)-CUT)//30000
                assert limit <= 2
                for x in range(limit+1):
                    for y in range(limit+1-x):
                        if 0 <= a+b+y-x <= 28 and all(
                            area(q, x, y) >= CUT for q in range(50000, 81001, 100)):
                            choices.add((x, y))
            for x, y in sorted(choices):
                assert x+y <= 1
                n5 = a+b+y-2*x
                n6 = 28-x-y-n5
                assert min(n5, n6) >= 0 and a <= 8
                yield str(a)+str(b), '4'*x+'5'*n5+'6'*n6+'7'*y


# Only a proposal for signed coefficients. No assumption on actual point locations.
SCORE = {(0, 0): (77679, 81008, 79940), (0, 1): (76168, 79465, 78882),
         (0, 3): (66644, 70469, 69890), (1, 1): (74536, 77679, 77699),
         (1, 3): (64465, 68078, 68284), (3, 3): (53528, 57503, 58025)}


@lru_cache(None)
def face(u, k):
    return weighted(tuple(TYPES[i] for i in u), k)


def verify(line):
    s, *ts = line.split()
    assert len(s) == 30 and len(ts) == 56
    col = tuple(map(int, s))
    assert Counter(col) == {0: 14, 1: 14, 3: 2}
    deg = {0: 5, 1: 6, 3: 7}
    assert Counter(''.join(ts)) == {chr(65+i): deg[c] for i, c in enumerate(col)}
    adj = defaultdict(list)
    edges = []
    for t in ts:
        v = tuple(ord(a)-65 for a in t)
        assert len(set(v)) == 3
        row = []
        for j in range(3):
            x, y, z = v[j:]+v[:j]
            e = tuple(sorted((x, y)))
            row.append((e, z))
            adj[e].append(z)
        edges.append((tuple(col[i] for i in v), row))
    assert len(adj) == 84 and all(len(set(v)) == len(v) == 2 for v in adj.values())
    total = sum(up(2*TOP*TYPES[c][1], M) for c in col)
    charges = Counter()
    for u, row in edges:
        k = []
        for e, z in row:
            a, b = adj[e]
            score = SCORE[tuple(sorted(col[v] for v in e))]
            delta = score[(0, 1, 3).index(col[z])] - score[(0, 1, 3).index(col[a+b-z])]
            value = 35000*((delta > 2059) - (delta < -2059))
            charges[e] += value
            k.append(value)
        k = tuple(k)
        total += face(*min((u[j:]+u[:j], k[j:]+k[:j]) for j in range(3)))
    assert not any(charges.values())
    assert total < 4*(TOP-1)
    return 4*(TOP-1)-total


def audit(cases, lines, path):
    from atc85 import compare
    assert len(cases) == len(lines) == 8
    print("large small(degrees) raw survivors monomials weighted-links")
    count = total = 0
    for (a, b), line in zip(cases, lines):
        x, y, raw, passed, *entries = line.split()
        assert (x, y) == (a, b)
        print(a, b, raw, passed, *compare(a, b, entries))
        count += int(passed)
        total += int(raw)
    with open(path, encoding='ascii') as handle:
        gaps = [verify(line) for line in handle]
    assert len(gaps) == count == 551
    assert min(gaps) > 5720000000
    print("PASS", total, "coloured tables,", count, "shared-edge tests, gap > 0.00572")


def main():
    alpha, costs = coarse()
    cases = list(profiles(alpha, costs))
    data = [' '.join(map(str, alpha)), ' '.join(map(str, costs.values()))]
    data.extend(a+' '+b for a, b in cases)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp, 'disk')
        out = Path(tmp, 'tables')
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        str(ROOT/'disk85.cpp'), '-o', str(exe)], check=True)
        result = subprocess.check_output([str(exe), str(out)], input='\n'.join(data)+'\n',
                                         encoding='ascii')
        audit(cases, result.splitlines(), out)


if __name__ == '__main__':
    main()
