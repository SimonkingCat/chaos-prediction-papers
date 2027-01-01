"""R91. Recheck the finite witnesses of the clockless price proof."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

# Low seven bits are observed only via paid probes. Bits 7,8 are hidden lags.
A, B, C = 383, 506, 479
LOW = 127
SINGLE = (0, 1, 2, 4, 8, 16, 32, 64)


def update(x):
    a, b, c, d, e, f, g, h, i = [(x >> j) & 1 for j in range(9)]
    tests = (a+3*h+2*f+2*g >= 6, 3*b+3*d+3*i+f+g >= 6,
             a+b+3*h+3*d >= 7, a+b+3*i+2*g >= 6,
             2*b+h+3*d+f >= 6, a+h+3*f >= 4, 2*a+b+3*h+3*i+g >= 4)
    return sum(int(ok) << j for j,ok in enumerate(tests)) + 128*c + 256*e


F = tuple(map(update, range(512)))
JOINT = tuple(d for d in range(128) if (d & 5) != 5 or
              (F[A & ~d] & LOW) == (F[B & ~d] & LOW))
assert len(JOINT) == 104 and set(SINGLE) <= set(JOINT)


def reachable(menu):
    # Use an extra marker for the initial instant, not visible to the controller.
    queue = [512+(511 ^ d) for d in range(128) if d.bit_count() <= 2]
    assert len(queue) == 29
    graph = {}
    seen = set(queue)
    for x in queue:
        row = {}
        for d in ((0,) if x >= 512 else menu):
            obs = (x & LOW) & ~d
            y = F[(x & 511) & ~d]
            assert row.setdefault(obs,y) == y
            if y not in seen:
                seen.add(y)
                queue.append(y)
        graph[x] = row
    return graph


def lower(graph):
    # Any clockless controller must separate a pair if the current prediction
    # differs or identical predictions lead to different answers next time.
    def signature(x,d=0):
        y = F[x & ~d]
        return y & LOW, F[y] & LOW

    def forced(x):
        return {j+1 for j in range(7) if signature(x,1 << j) != signature(x)}

    assert F[507] == A and F[A] == B and F[B] == A
    assert F[511] == 511 and F[511 & ~32] == C and F[C] == C
    assert forced(A) == set(range(1,8))
    assert forced(B) == {2,4,5,6,7}
    assert forced(C) == {1,2,3,4,5,7}
    assert (B & LOW) ^ (A & ~1 & LOW) == 4
    assert (B & LOW) ^ (A & ~4 & LOW) == 1
    assert all(signature(A,d) != signature(B) for d in (1,4))

    # Four different labels on rows with display 127. With any of those
    # labels neither the 5-probe B path nor the 6-probe C path is possible.
    anchors = [127,255,383,511]
    assert all(x in graph for x in anchors)
    assert len({signature(x)[0] for x in anchors}) == 4
    assert all(signature(x) != signature(y) for x in anchors for y in (B,C))
    assert all((x & 122) == (B & 122) and (x & 95) == (C & 95) for x in anchors)
    assert (B & LOW) ^ (C & LOW) == 37  # sites 1, 3, 6
    assert (B & 122 & 95) == (C & 122 & 95)
    assert signature(B) != signature(C)

    # Four-color forcing chain, using shocks 0,1,4,32 only. The endpoints
    # of each link must both avoid all three pairwise conflicting blockers.
    conflicts = set()
    for x,y in combinations(graph,2):
        if any((graph[x][o] & LOW) != (graph[y][o] & LOW)
               for o in graph[x].keys() & graph[y].keys()):
            conflicts.update(((x,y),(y,x)))
    chain = [127,95,94,90,122]
    for p,q in zip(chain,chain[1:]):
        blockers = [p+128*j for j in range(3)]
        for z in (p+384,q+384):
            assert all(pair in conflicts for pair in combinations(blockers+[z],2))
    assert (A,511) in conflicts
    print("  lower witnesses: 7/5/6 forced probes, anchors, spare label, chain OK")


def cycles(graph):
    # A checked decreasing rank after identifying A,B proves completeness.
    def lump(x):
        return A if x == B else x

    level = dict.fromkeys(graph,0)
    for _ in range(len(graph)):
        nxt = {x:max(level[y]+(lump(x) != lump(y)) for y in row.values())
               for x,row in graph.items()}
        if nxt == level:
            break
        level = nxt
    else:
        raise AssertionError("Unexpected positive cycle")
    loops = defaultdict(set)
    for x,row in graph.items():
        for o,y in row.items():
            assert level[y] + (lump(x) != lump(y)) <= level[x]
            if lump(x) == lump(y):
                loops[x,y].add(o)
    assert dict(loops) == {(0,0):{0}, (478,478):{94}, (479,479):{95},
                           (511,511):{126,127}, (A,B):{127}, (B,A):{122}}
    print("  complete cycle list: four self-loops and one two-cycle")
    return loops


def label(x,k):
    if k == 0:  # 5-label scheme with bounded writes
        return 4 if x in (A,B) else (x >> 7) & 3
    if k >= 5 and x in (478,479):
        return 4
    if k >= 6 and x == B:
        return 5
    return (x >> 7) & 3


def inspect(m,o,k):
    # The decisions below may depend on m and already probed bits only.
    if k == 0:
        mask = 127
    elif m == 5:
        mask = 122
    elif m == 4:
        mask = 95
    elif m == 3 and o & 126 in (126,122):
        mask = 126
    elif m == 0 and o & 126 == 0:
        mask = 126
    else:
        mask = 127
    return m,mask,o & mask


def upper(graph,loops,k):
    # One output and new label per attainable probe transcript.
    table = {}
    for x,row in graph.items():
        m = label(x,k)
        for o,y in row.items():
            key = inspect(m,o,k)
            dest = y & LOW, label(y,k)
            assert table.setdefault(key,dest) == dest
    costs = {}
    for (x,y),observations in loops.items():
        m = label(x,k)
        costs[x] = (max(inspect(m,o,k)[1].bit_count() for o in observations),
                    int(label(y,k) != m))
    frontier = {(Fraction(costs[x][0]),Fraction(costs[x][1])) for x in (0,478,479,511)}
    frontier.add(tuple(Fraction(costs[A][j]+costs[B][j],2) for j in (0,1)))
    # Coefficients of affine functions (mean reads, mean writes).
    maximal = {p for p in frontier if not any(p!=q and p[0]<=q[0] and p[1]<=q[1]
                                             for q in frontier)}
    expected = {0:{(7,0)}, 4:{(7,0),(Fraction(13,2),1)},
                5:{(Fraction(13,2),1)}, 6:{(6,1)}}
    assert maximal == expected[k],maximal
    print("  policy", k or "bounded", "keys",len(table),"cycle costs",
          sorted((str(a),str(b)) for a,b in maximal))


def price(k,write):
    w = Fraction(write)
    if k < 4 or w < 0:
        raise ValueError("need at least four labels and nonnegative write price")
    if k == 4:
        return max(Fraction(7),Fraction(13,2)+w)
    return min(Fraction(7),(Fraction(13,2) if k == 5 else Fraction(6))+w)


if __name__ == "__main__":
    for menu,size,edges in [(SINGLE,159,624),(JOINT,181,2861)]:
        graph = reachable(menu)
        assert len(graph) == size and sum(map(len,graph.values())) == edges
        print(len(menu),"options,",size,"states,",edges,"state/display pairs")
        lower(graph)
        loops = cycles(graph)
        for k in [4,5,6,0]:
            upper(graph,loops,k)
    for w in ("0","1/4","1/2","3/4","1","2"):
        print("write",w,"K=4,5,6:",*[price(k,w) for k in (4,5,6)])
    print("PASS finite checks. See Price.md for the general lower-bound argument.")
