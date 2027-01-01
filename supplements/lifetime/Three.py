"""R90. Exhaustive checks for local steps of the depth-two theorem."""

from itertools import combinations, product


def signed_planes(plane, chars, full):
    """Truth sets of all eight signed half-sums (odd sign parity)."""
    for i in range(4):
        a, b, c, d = [chars[v] ^ (full if j == i else 0)
                      for j, v in enumerate(plane)]
        assert a ^ b ^ c ^ d == full
        majority = (a & b) | (b & c) | (a & c)
        yield majority
        yield full ^ majority


def joint_check():
    # Directions span the first four coordinates. Shared point is independent.
    v, full = 16, (1 << 32) - 1
    chars = [sum(1 << x for x in range(32) if (s & x).bit_count() % 2 == 0)
             for s in range(32)]
    g = list(signed_planes((16, 17, 18, 19), chars, full))
    h = list(signed_planes((16, 20, 24, 28), chars, full))
    others = set()
    candidates = [s for s in range(1, 32) if s != v]
    for s in candidates:
        others.update([chars[s], full ^ chars[s]])
    for a, b, c in combinations(candidates, 3):
        d = a ^ b ^ c
        if d > c and d != v:
            others.update(signed_planes((a, b, c, d), chars, full))
    assert all(x.bit_count() == 16 for x in others)
    joint = [a & b for a, b in product(g, h) if (a & b).bit_count() > 8]
    assert len(joint) == 32
    for both in joint:
        assert both.bit_count() == 10
        assert max((both & z).bit_count() for z in others) == 8
    print(f"rank-five pairs={len(joint)}, thirds={len(others)}, max=8/32")


def local_checks():
    simplex = (0, 1, 2, 4, 8)
    for slope, intercept in product(range(16), (0, 1)):
        if slope or intercept:
            assert any(((slope & v).bit_count() ^ intercept) & 1
                       for v in simplex)
    for k in range(5):
        assert (k - 1) * (k - 2) >= 6 * int(k == 4)
    for d in range(4):
        mask = (1 << d) - 1
        units = {0, 1 & mask, 2 & mask, 4 & mask}
        pairs = {a ^ b for a in units for b in units}
        for c in range(mask + 1):
            assert c in pairs or c == mask
            assert c in units or c ^ mask in units
    print("simplex, moment bound and complementary colors checked")


if __name__ == "__main__":
    joint_check()
    local_checks()
