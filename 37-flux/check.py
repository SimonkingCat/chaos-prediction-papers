"""Finite exact checks for Two Conservative Couplings of Heat and Chaos."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def kernel(q):
    def row(i):
        return comb(2 * q, i) if 0 <= i <= 2 * q else 0
    coeffs = [row(i) - 3 * row(i - 1) + 3 * row(i - 2) - row(i - 3)
              for i in range(2 * q + 4)]
    assert sum(coeffs) == 0
    return Q(sum(map(abs, coeffs)), 4 ** (q + 1))


def words(n, gap):
    counts = [1]
    for t in range(1, n + 1):
        counts.append(counts[-1] + counts[max(0, t - gap)])
    return counts[n]


def check():
    a = [kernel(q) for q in range(19)]
    assert a[0] == 2 and a[1] == Q(1, 2)
    assert all(x >= y for x, y in zip(a, a[1:]))
    assert sum(a) == Q(29589544235, 8589934592) < Q(7, 2)
    assert sum(a[6::6]) == Q(210902723, 2147483648) < Q(1, 10)
    assert sum(a[6::6]) + Q(1, 6) < Q(4, 15)
    factor = Q(24, 25)
    assert (1 - Q(9, 64) ** 2) ** 2 >= factor
    gap = Q(1, 50)
    assert Q(5, 16 ** 2) <= gap and 2 - factor * (2 - gap) <= Q(1, 10)
    gain = (Q(3, 4) * (factor * (2 - gap) - gap)
            - Q(1, 40) - Q(5, 16 ** 6) - Q(1, 6) - Q(7, 3) * Q(4, 15))
    assert gain > Q(9, 16)
    print("Kernel norms, product and signed heat gain verified. Gain =", gain)

    for n in range(11):
        for g in range(1, 10):
            count = 0
            for word in product((0, 1), repeat=n):
                ones = [i for i, b in enumerate(word) if b]
                count += all(j - i >= g for i, j in zip(ones, ones[1:]))
            assert count == words(n, g)
    for n in range(3, 41):
        offsets = list(range(0, 2 * ((n - 1) // 2), 2))
        for j, i in enumerate(offsets):
            assert (i - 1) % n not in offsets and (i + 1) % n not in offsets
            assert (i - 2) % n not in offsets[j:]
        assert {(i + s) % n for s in range(4) for i in offsets} == set(range(n))
    print("Word counts through length 10 and site schedules through size 40 verified.")

    n, t = 4096, 1024
    eta, delta = Q(1, n), Q(1, n * n)
    for e in (eta, eta + delta / 4):
        zeta = delta + max(eta - e, 0)
        k = 2
        while 16 ** k * zeta < 160 * eta:
            k += 1
        assert k == 5
        messages = words((t + 5) // 6, (k + 5) // 6) ** ((n - 1) // 2)
        assert messages == 1 << 350037
        print("Tolerance", e, "requires at least", (messages - 1).bit_length(), "bits.")


if __name__ == "__main__":
    check()
