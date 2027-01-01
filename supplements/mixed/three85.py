"""m=3: degree and ring cuts followed by complete disk and edge checks."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from tempfile import TemporaryDirectory
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import json

from two85 import ROOT, M, TOP, up, coarse, TYPES
from dot85 import weighted as face
from atc85 import compare


SCORE = {
    (0, 0): (77679, 81008, 78391, 79940, 81891),
    (0, 1): (76168, 79465, 77353, 78882, 80826),
    (0, 2): (67615, 71377, 68762, 70556, 72800),
    (0, 3): (66644, 70469, 68076, 69890, 72178),
    (0, 4): (65526, 69436, 67285, 69128, 71481),
    (1, 1): (74536, 77679, 76236, 77699, 79570),
    (1, 2): (65529, 69134, 67306, 69034, 71188),
    (1, 3): (64465, 68078, 66557, 68284, 70451),
    (1, 4): (63250, 66868, 65699, 67424, 69612),
    (2, 2): (56248, 60264, 58025, 60021, 62479),
    (2, 3): (54919, 58923, 57061, 59050, 61504),
    (2, 4): (53392, 57394, 55952, 57938, 60397),
    (3, 3): (53528, 57503, 56052, 58025, 60465),
    (3, 4): (51934, 55884, 54894, 56854, 59285),
    (4, 4): (50273, 54167, 53684, 55619, 58025),
}


@lru_cache(None)
def symmetric(u, k):
    # Edge j joins vertex j to j+1. The omitted vertex is j+2.
    return face(*min((tuple(u[j] for j in p),
                     tuple(k[(p[(j+2)%3]+1)%3] for j in range(3)))
                    for p in permutations(range(3))))


def gap(line, special):
    word, *tri = line.split()
    col = tuple(map(int, word))
    assert len(col) == 29 and len(tri) == 54 and sum(c >= 2 for c in col) == 3
    fs = [tuple(ord(c)-65 for c in t) for t in tri]
    adj = defaultdict(list)
    for t in fs:
        assert len(set(t)) == len(t) == 3 and min(t) >= 0 and max(t) < 29
        for j in range(3):
            x, y, z = t[j:]+t[:j]
            adj[min(x, y), max(x, y)].append(z)
    assert len(adj) == 81 and all(len(z) == len(set(z)) == 2 for z in adj.values())
    costs = {}
    for (x, y), (a, b) in adj.items():
        i, j = sorted((col[x], col[y]))
        sc = SCORE[i, j]
        dv = sc[col[a]] - sc[col[b]]
        costs[x, y, a] = costs[y, x, a] = dv
        costs[x, y, b] = costs[y, x, b] = -dv
    rows = [(tuple(col[x] for x in t), tuple(costs[t[j:]+t[:j]] for j in range(3)))
            for t in fs]
    base = 4*(TOP-1)-sum(up(2*TOP*TYPES[c][1], M) for c in col)
    for rate, cut in [(35000, 2059), (39000, 1500), (46000, 2500), (30000, 1300)]:
        margin = base
        for u, dv in rows:
            k = tuple(rate*((v > cut)-(v < -cut)) for v in dv)
            margin -= face(tuple(TYPES[c] for c in u), k)
        if margin > 0:
            return margin, False

    key = sha256(line.strip().encode('ascii')).hexdigest()
    if key not in special:
        raise ValueError(key)
    coef, signs = special[key]
    assert len(coef) == 29 and len(signs) == 162
    types = [(int(c >= 2), int(d, 16)*10000) for c, d in zip(col, coef)]
    assert max(t[1] for t in types if not t[0]) <= min(t[1] for t in types if t[0])
    margin = 4*(TOP-1)-sum(up(2*TOP*l, M) for _, l in types)
    charges = Counter()
    for j, t in enumerate(fs):
        k = tuple(23000*(int(v)-1) for v in signs[3*j:3*j+3])
        for r, v in enumerate(k):
            charges[tuple(sorted((t[r], t[(r+1)%3])))] += v
        margin -= symmetric(tuple(types[x] for x in t), k)
    assert not any(charges.values()) and margin > 0
    return margin, True


def profiles():
    rows = json.loads((ROOT/'rings85.json').read_text())['3']
    out = {}
    for small, large, _ in rows:
        assert len(small) == 26 and len(large) == 3
        assert sum(small)+sum(large) == 162 and max(small+large) <= 9
        b = large[::-1]
        if 7 in b and not (set(small) <= {5, 6} and set(large) <= {6, 7, 8}):
            b.remove(7)
            b.insert(0, 7)
        out[''.join(map(str, b)), ''.join(map(str, small))] = None
    assert len(out) == len(rows) == 24
    return out


def audit(lines, files):
    print("large small(degrees) raw survivors monomials weighted-links")
    cases = profiles()
    for line in lines:
        a, b, raw, passed, *entries = line.split()
        assert (a, b) in cases and cases[a, b] is None
        cases[a, b] = (int(raw), int(passed), *compare(a, b, entries))
    for a, b in sorted(cases):
        print(a, b, *cases[a, b])
    special = json.loads((ROOT/'charges85.json').read_text())
    data = []
    for path in files:
        with open(path, encoding="ascii") as f:
            data.extend(gap(t, special) for t in f)
    total = sum(row[0] for row in cases.values())
    assert len(data) == sum(row[1] for row in cases.values())
    assert min(data)[0] > 0
    print("PASS", total, "coloured tables,", len(data), "shared-edge tests,",
          sum(z for g, z in data), "with individual weights")


def main():
    alpha, costs = coarse()
    data = [' '.join(map(str, alpha)), ' '.join(map(str, costs.values()))]
    cases = list(profiles())
    workers = int(os.environ.get("MIXED_WORKERS", "1"))
    assert 1 <= workers <= len(cases)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp, 'disk')
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        str(ROOT/'disk85.cpp'), '-o', str(exe)], check=True)

        def batch(i):
            out = Path(tmp, f'tables-{i}')
            rows = data + [a+' '+b for a, b in cases[i::workers]]
            result = subprocess.check_output([str(exe), str(out)], input='\n'.join(rows)+'\n',
                                             encoding='ascii')
            return result.splitlines(), out

        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(batch, range(workers)))
        audit([line for lines, _ in results for line in lines],
              [path for _, path in results])


if __name__ == '__main__':
    main()
