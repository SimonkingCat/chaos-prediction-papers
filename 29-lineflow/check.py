"""Exact rational checks for the logistic-flow examples on [0,1]."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def value(poly, x):
    return sum(c * x**j for j, c in enumerate(poly))


def critical_points(poly):
    """Roots of G' in the interval, for the two rational examples."""
    assert len(poly) <= 4
    _, c, b, a = tuple(map(Q, poly)) + (Q(0),) * (4 - len(poly))
    b, a = 2 * b, 3 * a
    if not a:
        roots = [-c / b] if b else []
    else:
        disc = b * b - 4 * a * c
        if disc < 0:
            roots = []
        else:
            root = Q(isqrt(disc.numerator), isqrt(disc.denominator))
            assert root**2 == disc, "examples require rational critical points"
            roots = [(-b - root) / (2 * a), (-b + root) / (2 * a)]
    return sorted(set(x for x in roots if 0 < x < 1))


def inward_sign(poly, endpoint):
    """First nonzero Taylor coefficient of G(endpoint +/- r) - G(endpoint)."""
    direction = 1 - 2 * endpoint
    for k in range(1, len(poly)):
        coef = sum(poly[i] * comb(i, k) * endpoint**(i-k)
                   for i in range(k, len(poly))) * direction**k
        if coef:
            return 1 if coef > 0 else -1
    return 0


def extrema(poly):
    samples = [Q(0), Q(1)] + critical_points(poly)
    values = [value(poly, x) for x in samples]
    return min(values), max(values)


def threshold(poly):
    lo, hi = extrema(poly)
    return max(max(hi - value(poly, x), value(poly, x) - lo)
               for x in (0, 1)) / 2


def passes(poly, tolerance):
    assert tolerance > 0
    lo, hi = extrema(poly)
    lower, upper = hi - 2 * tolerance, lo + 2 * tolerance
    for end in (0, 1):
        v = value(poly, end)
        if not lower <= v <= upper:
            return False
        sign = inward_sign(poly, end)
        if (v == lower and sign < 0) or (v == upper and sign > 0):
            return False
    return True


def check():
    linear = (Q(0), Q(1))
    cubic = (Q(0), Q(-3, 8), Q(11, 8), Q(-1))
    assert critical_points(linear) == []
    assert threshold(linear) == Q(1, 2)
    assert passes(linear, Q(1, 2))
    assert critical_points(cubic) == [Q(1, 6), Q(3, 4)]
    assert extrema(cubic) == (Q(-25, 864), Q(9, 128))
    assert value(cubic, Q(3, 4)) == Q(9, 128)
    assert threshold(cubic) == Q(9, 256)
    assert value(cubic, 0) == value(cubic, 1) == 0
    assert inward_sign(cubic, 0) == -1 and inward_sign(cubic, 1) == 1
    assert not passes(cubic, Q(9, 256))
    print("At equality the linear output passes at 1/2 and the cubic fails at 9/256.")
    for poly in (linear, cubic):
        for j in range(1, 101):
            e = threshold(poly)
            assert passes(poly, e + e / (j + 1))
            assert not passes(poly, e - e / (j + 1))
    print("400 rational strict-side tests passed.")

    # exp(2) is strictly larger than this positive partial sum.
    exp2_lower = sum(Q(2**k, factorial(k)) for k in range(4))
    assert 3 / exp2_lower < Q(3, 5)
    assert Q(3, 5) / (1 + Q(3, 5)) == Q(3, 8)
    arrivals = list(range(0, 1001, 2))
    assert all(t - s >= 2 for s, t in zip(arrivals, arrivals[1:]))
    messages = len(arrivals)
    assert messages == 501 and (messages - 1).bit_length() == 9
    print("At T=1000 the packing gives a lower bound of 501 messages and 9 bits.")


if __name__ == "__main__":
    check()
