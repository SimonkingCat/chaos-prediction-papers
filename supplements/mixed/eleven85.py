"""Exclude 11 large + 10 small vertices. Python 3.10+ standard library."""
from collections import Counter
from functools import lru_cache
from itertools import product
from faces85 import F as SCALE, TOP, check_radii, table

if not __debug__:
    raise RuntimeError("Run without -O")

# (large flag, low degree, high degree, low large-neighbor count, high count,
#  angle multiplier in millionths, three corner allowances in 1e-7)
ROWS = [
    (0, 3, 4, 0, 20, 0, 957891, 957891, 957891),
    (0, 5, 5, 0, 2, 57800, 66117, 78627, 93869),
    (0, 5, 5, 3, 5, 74000, -114974, -125867, -133906),
    (0, 6, 20, 0, 20, 74000, -98551, -98551, -98551),
    (1, 3, 5, 0, 20, 74000, 604204, 604204, 604204),
    (1, 6, 6, 0, 3, 119000, 55020, 55051, 55082),
    (1, 6, 6, 4, 6, 124000, 14016, 5523, -2971),
    (1, 7, 7, 0, 7, 130000, -45375, -45375, -45375),
    (1, 8, 20, 0, 20, 130000, -22613, -22613, -22613),
]
UNIT = SCALE // 10**7
SMALL, LARGE, DEGREE, PENALTY = 3331437, 6986977, 136720, 46752
COEFF = [(row[0], row[5]) for row in ROWS]
ANGLE = [-(-2*TOP*v//10**6) for _, v in COEFF]


def category(large, d, k):
    i, = [i for i, (flag, lo, hi, a, b, *_) in enumerate(ROWS)
          if flag == large and lo <= d <= hi and a <= k <= b]
    return i


def defect(large, d):
    if large:
        return 0 if d in (5, 6) else 2
    return 0 if d == 5 else 1 if d == 4 else 2


def restrict(bounds):
    assert SCALE == 10**12
    for f, val in bounds.items():
        total = sum(ROWS[i][0] for i in f)
        credit = sum(ROWS[i][6 + total - ROWS[i][0]] for i in f)
        assert val <= (credit - 400) * UNIT, (f, val, credit)

    for large in (0, 1):
        for d in range(3, 21):
            for k in range(d + 1):
                i = category(large, d, k)
                a, b, c = ROWS[i][-3:]
                for t in range(int(0 < k < d), min(k, d-k) + 1):
                    credit = (d-k-t)*a + 2*t*b + (k-t)*c
                    rhs = (LARGE if large else SMALL) + DEGREE*d - PENALTY*defect(large, d)
                    assert ANGLE[i] + credit*UNIT <= (rhs + 4)*UNIT
    total = 10*SMALL+11*LARGE+114*DEGREE-2*PENALTY+21*4-38*400
    assert total*UNIT < 4*(TOP-1)
    print('PASS degree and star restrictions, defect <= 1')


def fives(B):
    return 6 - 3*len(B) + sum(B)


def canon(B):
    return min(w[i:]+w[:i] for w in [B, B[::-1]] for i in range(len(B)))


def children(B, n6, ids, first):
    """Yield a removed face with one or two remaining disks."""
    h = len(B)
    i = B.index(min(B))
    B, ids = B[i:]+B[:i], ids[i:]+ids[:i]
    a, b = ids[:2]
    if B[0] == 1:
        if h > 3:
            rest = (B[1]-1,) + B[2:-1] + (B[-1]-1,)
            yield (a,b,ids[-1]), (rest,n6,ids[1:],first), None
        return
    for deg, count in [(5, fives(B)), (6, n6)]:
        if count:
            rest = (B[0]-1,deg-1,B[1]-1)+B[2:]
            order = (a,first)+ids[1:]
            yield (a,b,first), (rest,n6-(deg==6),order,first+1), None
    for j in range(3,h-1):
        for t in range(1,B[j]-1):
            L = (B[1]-1,)+B[2:j]+(t,)
            R = (B[j]-1-t,)+B[j+1:]+(B[0]-1,)
            for left in range(n6+1):
                dl = (L,left,ids[1:j+1],first)
                dr = (R,n6-left,ids[j:]+(a,),first+left+fives(L))
                yield (a,b,ids[j]), dl, dr


def possible(B,n6,*_):
    n5 = fives(B)
    if len(B) < 3 or min(n5,n6) < 0 or min(B) < 1:
        return False
    if max(B) > n5+n6+len(B)-2:
        return False
    return exists(canon(B), n6)


@lru_cache(None)
def exists(B,n6):
    if len(B)==3 and fives(B)+n6==0:
        return B==(1,1,1)
    for _, left, right in children(B,n6,tuple(range(len(B))),len(B)):
        if possible(*left) and (right is None or possible(*right)):
            return True
    return False


def disks(B,n6,ids,first):
    if not possible(B,n6):
        return
    if len(B)==3 and n6+fives(B)==0:
        yield (ids,)
        return
    for face, left, right in children(B,n6,ids,first):
        if not possible(*left) or (right is not None and not possible(*right)):
            continue
        for A in disks(*left):
            if right is None:
                yield (face,)+A
            else:
                for D in disks(*right):
                    yield (face,)+A+D


def maps(d,n6):
    for B in product((3,4),repeat=d):
        if B != canon(B):
            continue
        ids = tuple(range(1,d+1))
        star = tuple((0,i,ids[j-1]) for j,i in enumerate(ids))
        for triangles in disks(B,n6-B.count(4),ids,d+1):
            yield star+triangles


def audit_maps(d,n6,bounds):
    count = worst = 0
    for faces in maps(d,n6):
        deg = Counter(i for face in faces for i in face)
        assert len(faces)==38 and len(deg)==21 and deg[0]==d
        assert Counter(deg.values())[6]==n6
        adj = {i:set() for i in deg}
        for f in faces:
            for i in f:
                adj[i].update(f)
        for i in adj:
            adj[i].remove(i)
        if not all(len(adj[i])==deg[i] for i in adj):
            continue
        for j in deg:
            if not j or deg[j]!=5:
                continue
            large = {i for i in deg if deg[i]==6} | {j}
            if d==5:
                large.add(0)
            assert len(large)==11
            c = {i:category(i in large,deg[i],len(adj[i]&large)) for i in deg}
            total = sum(bounds[tuple(sorted(c[i] for i in f))] for f in faces)
            total += sum(ANGLE[t] for t in c.values())
            assert total < 4*(TOP-1)
            count += 1
            worst = max(worst,total)
    assert count == (3030 if d==4 else 2750)
    print("PASS root", d, "colored maps", count, "gap >",
          (4*(TOP-1)-worst)//10**6, "millionths")


def main():
    check_radii()
    bounds = table(COEFF)
    restrict(bounds)
    audit_maps(4,10,bounds)
    audit_maps(5,9,bounds)
    print('PASS no covering with 11 four-bit and 10 five-bit messages')


if __name__ == '__main__':
    main()
