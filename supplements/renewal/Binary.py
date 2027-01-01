"""R89 two-bit, four-frequency lemma. Python 3.10+, no dependencies.

The tests below enumerate local sign configurations and all size-six subsets
of a four-dimensional cube. Binary.md provides the dimension-free argument.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


def character(k, n=4):
    return sum(1 << x for x in range(1 << n) if not (x & k).bit_count() % 2)


def coefficients(mask, n=4):
    size = 1 << n
    c = {k: size - 2 * (mask ^ character(k, n)).bit_count()
         for k in range(size)}
    return {k: v for k, v in c.items() if v}


def signature(mask):
    c = coefficients(mask)
    if len(c) == 1:
        assert abs(next(iter(c.values()))) == 16
    else:
        assert len(c) == 4 and all(abs(v) == 8 for v in c.values())
        a, b, d, e = c
        assert a ^ b ^ d ^ e == 0 and sum(v < 0 for v in c.values()) % 2
    return c


def mux():
    full = (1 << 16) - 1
    chars = [character(k) for k in range(16)]
    signed = chars + [full ^ c for c in chars]
    seen = set()
    for control, left, right in product(chars[1:], signed, signed):
        seen.add((left & control) | (right & (full ^ control)))
    counts = Counter()
    balanced = {}
    for f in seen:
        c = signature(f)
        counts[len(c)] += 1
        if 0 not in c:
            assert f.bit_count() == 8
            balanced[f] = c
    # 35 directions, four cosets and eight allowed sign assignments.
    assert counts == {1: 32, 4: 35*4*8}
    assert len(balanced) == 30 + 35*3*8
    return balanced


def density_check(signs):
    # Replace a larger success set by any subset of size six.
    hits = defaultdict(list)
    for mask, spectrum in signs.items():
        yes = [x for x in range(16) if mask >> x & 1]
        for cell in combinations(yes, 6):
            hits[cell].append(set(spectrum))
    count = 0
    for cell in combinations(range(16), 6):
        if (group := hits.get(cell)):
            assert set.intersection(*group)
            count += 1
    return count


def sharp():
    # At density 5/16 the projected common-frequency claim fails.
    a, b, c, d = map(character, (1, 2, 4, 8))
    spectra = []
    good = (1 << 16) - 1
    for u, v, w in combinations((a, b, c, d), 3):
        f = (u & v) | (v & w) | (w & u)
        spectra.append(set(signature(f)))
        good &= f
    assert good.bit_count() == 5 and not set.intersection(*spectra)
    assert all(set.intersection(*g) for g in combinations(spectra, 3))
    return good


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    signs = mux()
    active = density_check(signs)
    sharp()
    print("PASS 15360 parity switches, 870 balanced signed spectra")
    print(f"PASS 8008 size-six sets, {active} with applicable signs, 5/16 obstruction")


if __name__ == "__main__":
    main()
