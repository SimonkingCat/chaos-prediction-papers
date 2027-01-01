"""Integer certificates for the eleven-cell paper. Run with assertions."""
from bisect import bisect_left, bisect_right
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
OFFSETS = sorted(set(range(-11, 12)) - {-10, 10})


def terminal():
    seen = {}
    for word in product(range(3), repeat=11):
        path = {}
        while word not in seen and word not in path:
            path[word] = len(path)
            word = tuple((word[i-1]+word[i]+word[(i+1)%11]+1)//3
                         for i in range(11))
        if word in seen:
            q = seen[word]
        else:
            q = sum(word)-11
            assert all(sum(v) == 11+q for v, j in path.items() if j >= path[word])
        seen.update(dict.fromkeys(path, q))
    assert sorted(set(seen.values())) == OFFSETS and len(seen) == 3**11
    print("cycle audit", len(seen), "offsets", len(OFFSETS), flush=True)


def lower():
    blocks = (HERE/'witnesses.txt').read_text().strip().split('\n\n')
    points, starts = [], []
    for block in blocks:
        starts.append(len(points))
        points.extend(tuple(map(int, line.split())) for line in block.splitlines())
    starts.append(len(points))
    assert len(points) == 2836 and starts[1] == 2205 and len(blocks) == 17
    D = 10**48
    assert all(q in OFFSETS and abs(z) <= 10**17 for q, z in points)
    x = [z*(D//10**17) for q, z in points]
    error = 0
    allowed = [(1 << i)-1 for i in range(len(points))]
    for j in range(8):
        vals = [q*D+11*t for (q, z), t in zip(points, x)]
        order = sorted(range(len(vals)), key=vals.__getitem__)
        col = [vals[i] for i in order]
        masks = [0]
        for i in order:
            masks.append(masks[-1] | (1 << i))
        radius = 11*(D+2*error)
        for i, v in enumerate(vals):
            allowed[i] &= (masks[bisect_right(col, v+radius)] ^
                           masks[bisect_left(col, v-radius)])
        x = [D+8*t*t*(t*t-D*D)//(D**3) for t in x]
        error = 16*error+1
    anchors = (1 << starts[1])-1
    assert not any(allowed[:starts[1]])
    for l, r in zip(starts[1:], starts[2:]):
        chosen = {}
        for i in range(l, r):
            assert not allowed[i] & (((1 << l)-1) ^ anchors)
            avail = allowed[i] & anchors
            for u, color in chosen.items():
                if not (allowed[i] >> u) & 1:
                    avail &= ~color
            if not avail:
                break
            if not avail & (avail-1):
                chosen[i] = avail
        else:
            raise AssertionError(("no contradiction", l, r))
    print("packing and forced groups", starts[1], len(blocks)-1, flush=True)


def upper():
    rows = [tuple(map(int, s.split())) for s in (HERE/'table.txt').read_text().splitlines()]
    assert len(rows) == len(set(rows)) == 4096 and all(len(a)==8 for a in rows)
    assert min(max(abs(2*10+u-a-11) for u, a in zip([-22]+[22]*7, row))
               for row in rows) == 13
    masks = {}
    for j in range(8):
        for v in range(-44, 44):
            masks[j, v] = sum(1 << i for i, a in enumerate(rows)
                              if a[j] <= v < a[j]+22)
    H = 10**15
    D = 22*H

    def square_map(l, r):
        bottom = 0 if l <= 0 <= r else min(l*l, r*r)
        return 2*bottom//D-D, (2*max(l*l, r*r)+D-1)//D-D

    def walk(j, lo, hi, active):
        total = 0
        for v in range(lo//H, (hi-1)//H+1):
            l, r = max(lo, v*H), min(hi, (v+1)*H)
            assert l < r and -22 <= v < 22
            new = [b & masks[j, 2*q+v] for b, q in zip(active, OFFSETS)]
            assert all(new)
            if j == 7:
                total += 1
            else:
                total += walk(j+1, *square_map(*square_map(l, r)), new)
        return total

    count = walk(0, -D, D, [(1 << len(rows))-1]*len(OFFSETS))
    assert count == 843556
    print("covered words", count, "offset-word pairs", 21*count, "rows", len(rows))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    terminal()
    lower()
    upper()
