"""Identify the leading rational witness's scaled hull with graph 339."""
from itertools import combinations
import json
from witnesses85 import ROOT, sub, cross, dot
from ten85 import graph, canonical, classes


def main():
    rows = json.loads((ROOT/"witnesses85.json").read_text())
    row = max(rows, key=lambda r: r['ell'])
    assert row["short"] == 10
    a, b = row["targets"]
    pts = [tuple(v*(b if i < 10 else a) for v in p)
           for i, p in enumerate(row["vectors"])]
    fs = []
    for i, j, k in combinations(range(22), 3):
        n = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
        offsets = [dot(n, sub(p, pts[i])) for p in pts]
        if min(offsets) < 0 < max(offsets):
            continue
        assert offsets.count(0) == 3 and i < 10 <= k
        fs.append((i, j, k))
    nbr, around = graph(fs)
    assert all(len(s) == (6 if i < 10 else 5) for i, s in enumerate(nbr))
    key = canonical(fs, nbr, around)
    match = [j for j, other, *_ in classes()[0] if canonical(other, *graph(other)) == key]
    assert match == [339]
    print("PASS integer hull at witness targets, m=10, all 40 faces mixed, class 339")


if __name__ == "__main__":
    main()
