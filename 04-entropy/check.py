"""Exact rational checks of spectral inversion and real base-four grid collisions."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def inverse_checks():
    n = 0
    # Squared determinants differ by an exact rational even for irrational roots.
    for den in range(1, 33):
        for a in range(den+1):
            for b in range(den-a+1):
                for c in range(den-a-b+1):
                    d = den-a-b-c
                    gain = min(a+c, b+d)-min(a, b)-min(c, d)
                    W = abs(a+c-b-d)
                    assert gain*(gain+W) == max(0, a*d+b*c-a*c-b*d)
                    assert 0 <= 2*gain <= den
                    assert a*d+b*c-a*c-b*d == -(a-b)*(c-d)
                    n += 1
    print("Exact inversion identities", n)


S = 2**140


def sqrt_bounds(x):
    n = isqrt(x.numerator*S*S//x.denominator)
    return Q(n, S), Q(n+1, S)


def small_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 28
    v = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return v, v+2*z**(2*n+1)/((2*n+1)*(1-z*z))


ln2lo, ln2hi = small_log(Q(2))


def neglog(x):
    assert 0 < x <= 1
    j = 0
    while x < 1:
        x *= 2
        j += 1
    lo, hi = small_log(x)
    return j-hi/ln2lo, j-lo/ln2hi


def entropy(x, side):
    assert 0 < x < Q(1, 2)
    return x*neglog(x)[side]+(1-x)*neglog(1-x)[side]


def code(left, right, B):
    xlo = (1-sqrt_bounds(1-4*left)[1])/2
    xhi = (1-sqrt_bounds(1-4*right)[0])/2
    a = entropy(xlo, 0)*2**B
    b = entropy(xhi, 1)*2**B
    n = int(a+Q(1, 2))
    assert n-Q(1, 2) < a <= b < n+Q(1, 2)
    return n


def grid(B):
    k = Q(3, 7)
    lo, hi = sqrt_bounds(1-k*k)
    p, P = 1-hi, 1-lo
    assert Q(1, 12) < p < P < Q(1, 9) and k-P > Q(1, 4)
    w = Q(isqrt(2**B//(B*40**2)), 2**B)
    assert Q(1, 64**2) <= w*w*B*2**B <= Q(1, 32**2)
    # First cell has left mass and signed mass both equal to p_exact*w.
    Z = [(p*w/2, P*w/2), (p*w/2-P**2*w*w, P*w/2-p**2*w*w)]
    # Second cell has left mass w and signed mass k*w.
    l, u = sqrt_bounds(1-2*w+(1-k*k)*w*w)
    for sign in (1, -1):
        t = w*(1-w)+sign*k*k*w*w
        Z.append(((t-w*hi*u)/2, (t-w*lo*l)/2))
    readings = [code(a, b, B) for a, b in Z]
    assert len(set(readings)) == 1
    assert ((k-P)*w/2)**2 > Q(1, 512**2*B*2**B)
    print("B", B, "w", w, "four equal integer codes", readings)


inverse_checks()
for B in (32, 40, 48, 64):
    grid(B)
