"""Reproduce the local mixed-potential identities in Tidal.md (Python 3.10+).
All nonintegral numbers are exact fractions. No trajectory integrator.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt


def dot(u, v):
    return sum(i*j for i, j in zip(u, v))


def norm(u):
    s = Q(dot(u, u))
    root = Q(isqrt(s.numerator), isqrt(s.denominator))
    assert root**2 == s > 0
    return root


def times(s, u):
    return tuple(s*z for z in u)


def plus(u, v):
    return tuple(i+j for i, j in zip(u, v))


# Polynomial maps for Q[t,z]/(t^3,z^4).
def mul(F, H):
    out = {}
    for (i, j), a in F.items():
        for (k, l), b in H.items():
            key = (i+k, j+l)
            if i+k <= 2 and j+l <= 3:
                out[key] = out.get(key, 0) + a*b
    return out


def source(u, v, acc, x, mu):
    """Expand mu/|u+v t+acc t^2/2 - z x| directly about (0,0)."""
    d = norm(u)
    poly = {}
    for U, V, A, X in zip(u, v, acc, x):
        part = {(0, 0): U, (1, 0): V, (2, 0): Q(A, 2), (0, 1): -X}
        for key, value in mul(part, part).items():
            poly[key] = poly.get(key, 0) + value/d**2
    assert poly.pop((0, 0)) == 1
    out = {}
    power = {(0, 0): Q(1)}
    coeff = mu/d
    # Terms of total degree >5 vanish in the truncated ring.
    for n in range(6):
        for key, value in power.items():
            out[key] = out.get(key, 0) + value*coeff
        power = mul(power, poly)
        coeff *= Q(-1-2*n, 2*(n+1))
    return out


ZERO = (0, 0, 0)


def raw(x, y, a, b, mu2, mu3, acc1=ZERO, acc2=ZERO):
    X = source(x, a, acc1, x, mu2)
    Y = source(y, b, acc2, x, mu3)
    lam = 15*dot(x, y)/(2*norm(y)**2)
    def D(i, j):
        return factorial(i)*factorial(j)*(X.get((i, j), 0)+Y.get((i, j), 0))
    return D(1, 2), D(1, 3), lam*D(1, 2)-D(1, 3), lam*D(2, 2)-D(2, 3)


def model(x, y, a, b, mu2, mu3):
    r, d, c = norm(y), norm(x), dot(x, y)
    s = d**2
    gamma = 9*mu3*s/r**5
    radial = mu2*(24-45*c/r**2)*dot(x, a)/d**3
    radial -= 15*mu3*c*(3*s+c**2/r**2)*dot(y, b)/(2*r**7)
    half = Q(dot(x, b)+dot(y, a), 2)
    beta = half-dot(x, b)
    return gamma, radial, half, beta


def verify():
    positions = [(1, 0, 0), (0, Q(4, 3), 0), (-2, 0, 0), (2, 1, 2),
                 (Q(3, 5), 0, Q(-4, 5)), (0, 1, 0)]
    speeds = [(0, 0, 0), (1, -1, 2), (1, 1, Q(1, 3))]
    masses = [(1, 1), (Q(3, 5), Q(2, 7))]
    n = 0
    for x, y, a, b, (u, v) in product(positions, positions, speeds, speeds, masses):
        if x == y:
            continue
        z = raw(x, y, a, b, u, v)[2]
        gamma, radial, half, beta = model(x, y, a, b, u, v)
        assert gamma >= Q(v, 108)
        assert half-(z-radial)/gamma == beta
        n += 1
    assert n == 540
    print('PASS direct potential series, exact recoveries', n)
    x, y = (1, 0, 0), (0, 2, 0)
    records = []
    for sign in (-1, 1):
        a, b = (0, Q(sign, 2), 0), (-sign, 0, 0)
        g, R, half, beta = model(x, y, a, b, 1, 1)
        rec = raw(x, y, a, b, 1, 1)
        assert (g, R, half, beta) == (Q(9, 32), 0, 0, sign)
        assert rec[0] == 0 and rec[2] == -sign*Q(9, 32)
        records.append(rec[2])
    gap = abs(records[0]-records[1])
    assert gap > 2*Q(1, 4) and gap == 2*Q(9, 32)
    print('PASS quadrupole blind, mixed branch threshold', gap/2)
    y = (0, Q(4, 3), 0)
    gamma = Q(2187, 1024)
    for t in (Q(1, 16), Q(1, 128), Q(1, 4096)):
        for u in (t, -t):
            for a, b in (((-1+u, 0, 0), (-24*u/gamma, -Q(4, 3), 0)),
                         ((-1, 0, 1+u), (0, -Q(4, 3), 0))):
                assert raw(x, y, a, b, 1, 1)[2] == -24
    print('PASS order-one and order-two lower-bound families')
    # Newtonian relative accelerations, unit masses, G=1, both speeds zero.
    inv = 1/norm(plus(y, times(-1, x)))**3
    ax = plus(times(-2-inv, x), times(inv-1/norm(y)**3, y))
    ay = plus(times(inv-1, x), times(-2/norm(y)**3-inv, y))
    true = raw(x, y, ZERO, ZERO, 1, 1, ax, ay)
    straight = raw(x, y, ZERO, ZERO, 1, 1)
    bias = 24*(-2-inv)+gamma*(inv-1)
    assert true[2] == straight[2] == straight[3] == 0
    assert true[3] == bias != 0
    print('PASS exact second derivative acceleration correction', bias)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    verify()
