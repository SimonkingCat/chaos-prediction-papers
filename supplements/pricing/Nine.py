"""Nine-bit parity requests. Exact tests for a fixed partition or a fixed family."""
from functools import cache
from itertools import combinations

N = 511
ALL = (1 << 512) - 1
EXAMPLE = (29, 339, 218, 47, 135, 316, 54, 397, 406, 99, 120, 464)


def bits(values):
    return sum(1 << i for i in set(values))


@cache
def balls():
    return tuple(bits(t for t in range(512) if (t ^ s).bit_count() <= 3)
                 for s in range(512))


def spaces():
    ball = balls()
    for i, j in combinations(range(1, 512), 2):
        if i ^ j > j:
            yield i, j, ball[0] | ball[i] | ball[j] | ball[i ^ j]


def affine(queries):
    """A set of masks is represented by a 512-bit integer."""
    if type(queries) is not int or not 0 <= queries <= ALL:
        raise ValueError("expected a 512-bit nonnegative integer")
    return next(((a, b) for a, b, hits in spaces() if not queries & ~hits), None)


@cache
def orthogonal():
    return tuple(bits(s for s in range(512) if (s & x).bit_count() % 2 == 0)
                 for x in range(512))


def feasible(labels):
    """Bit s is on iff a three-read tree can answer s in each label class."""
    if len(labels) != 512 or any(type(v) is not int or not 0 <= v < 4 for v in labels):
        raise ValueError("expected 512 labels in {0,1,2,3}")
    orth = orthogonal()
    zero = tuple(orth[1 << i] for i in range(9))

    @cache
    def dp(group, depth):
        if group.bit_count() <= 1:
            return ALL
        if depth == 0:
            x = (group & -group).bit_length() - 1
            ans = ALL
            while group:
                y = (group & -group).bit_length() - 1
                ans &= orth[x ^ y]
                group &= group - 1
            return ans
        # Nontrivial splits suffice. A constant test can always be skipped.
        ans = 0
        for z in zero:
            left = group & z
            if left and left != group:
                ans |= dp(left, depth - 1) & dp(group ^ left, depth - 1)
        return ans

    ans = ALL
    for m in range(4):
        ans &= dp(bits(x for x, v in enumerate(labels) if v == m), 3)
    dp.cache_clear()
    return ans


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    q = bits(EXAMPLE)
    assert q.bit_count() == 12
    assert all(x.bit_count() in (4, 5) for x in EXAMPLE)
    assert len({min(x, x ^ N) for x in EXAMPLE}) == 11
    assert sum(1 for _ in spaces()) == 43435 and affine(q) is None
    counts = []
    for s in EXAMPLE:
        reduced = q ^ (1 << s)
        counts.append(sum(not (reduced & ~hits) for _, _, hits in spaces()))
    assert counts == [26, 25, 31, 11, 31, 40, 32, 22, 34, 13, 15, 6]
    for s, a, b in ((47, 28, 451), (464, 115, 156)):
        covered = balls()[0] | balls()[a] | balls()[b] | balls()[a ^ b]
        assert q & ~covered == 1 << s
    easy = [s for s in range(512) if s.bit_count() == 4 and s & 1]
    assert len(easy) == 56
    expanded = easy + [N ^ s for s in easy] + [s for s in range(512) if s.bit_count() >= 6]
    assert bits(expanded) & ~(balls()[0] | balls()[1] | balls()[510] | balls()[511]) == 0
    print("PASS no affine code for 12 requests in 11 pairs, deletion counts", *counts)
    assert feasible([0] * 512) == balls()[0]
    for a, b in ((1, 2), (37, 511), (165, 357)):
        labels = [((a & x).bit_count() % 2) + 2 * ((b & x).bit_count() % 2)
                  for x in range(512)]
        actual = feasible(labels)
        assert actual == balls()[0] | balls()[a] | balls()[b] | balls()[a ^ b]
    # A nonlinear example: parity on a fixed set XOR a bit selected by bit 0.
    labels = [((127 & x).bit_count() + (x >> (1 + (x & 1)))) % 2
              for x in range(512)]
    actual = feasible(labels)
    assert actual >> 127 & 1
    print("PASS fixed-partition DP, nonlinear example accepts", actual.bit_count(),
          "requests, affine basis", affine(actual))


if __name__ == "__main__":
    main()
