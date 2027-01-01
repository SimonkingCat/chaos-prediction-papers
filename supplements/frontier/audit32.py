"""Independent audit of the 32-direction lower construction and upper constants.
Python 3.10+ standard library. All interval endpoints are scaled integers.
"""
from itertools import combinations, product
from math import isqrt
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = 10**48


class I:
    def __init__(self, lo, hi):
        assert type(lo) is type(hi) is int and lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        b = num(other)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-num(other))

    def __rsub__(self, other):
        return num(other) + (-self)

    def __mul__(self, other):
        b = num(other)
        corners = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(corners)//S, -((-max(corners))//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = num(other)
        assert b.lo > 0
        return self * I(S*S//b.hi, -((-S*S)//b.lo))

    def __rtruediv__(self, other):
        return num(other) / self

    def __lt__(self, other):
        return self.hi < num(other).lo

    def __gt__(self, other):
        return num(other).hi < self.lo

    def __abs__(self):
        return I(0, max(-self.lo, self.hi))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def show(self, digits=22):
        assert 0 < digits < 48
        k = 10**(48-digits)
        return f'[{self.lo//k}, {-((-self.hi)//k)}] / 10^{digits}'


def num(x):
    if isinstance(x, I):
        return x
    assert type(x) in (str, int, Fraction)
    t = Fraction(x)*S
    return I(int(t//1), -int((-t)//1))


def cos(x):
    # Consecutive Taylor partial sums up to x^60 and x^62.
    assert 0 < x < 4
    t = s = num(1)
    for j in range(1, 32):
        t = -t*x*x/((2*j)*(2*j-1))
        s = s+t
    return I(s.lo, (s-t).hi)


def asin(z):
    # Positive series. Successive terms have ratio at most z^2.
    assert 0 < z < num('0.5')
    t, s = z, num(0)
    for j in range(76):
        s = s+t
        t = t*z*z*((2*j+1)**2)/((2*j+2)*(2*j+3))
    return I(s.lo, (s+t/(1-z*z)).hi)


def atan(t):
    # sin(theta/2) from cos(theta) = 1/sqrt(1+t^2), theta in (0, pi/2).
    assert t > 0
    return 2*asin(((1-1/(1+t*t).sqrt())/2).sqrt())


PI = 4*atan(num(1))
RT5 = num(5).sqrt()
RT3 = num(3).sqrt()
A = (5-2*RT5).sqrt()
B = (RT3-A)/(1+RT3*A)
C = 1/(A*A+2*A*B).sqrt()


def margins():
    # Half-angle evaluation using cos(x). No calls to atan Taylor expansions.
    def g(x):
        assert 0 < x < PI
        z = cos(x)
        return atan(((1-z)/(1+z)).sqrt()/C)

    def slope(x):
        return C/(1+C*C+(C*C-1)*cos(x))

    def gap(label, d):
        assert d > 0, label
        print(label, 'gap at least', d.lo*10**9//S, 'x 10^-9')

    assert num('3.14159265358979323846') < PI < num('3.14159265358979323847')
    assert num('0.92260219454398946') < C < num('0.92260219454398948')
    u, v = 2*atan(C*A), 2*atan(C*B)
    assert 0 < v < u < PI
    # Diagnostic only: the equalities follow from the exact analytic identities.
    for d in (2*u+v-PI, 5*g(u)-PI, 15*g(v)-2*PI):
        assert d.lo <= 0 <= d.hi and d.hi-d.lo < 10**12
    gu, gv = slope(u), slope(v)
    lam = 2*(gv-gu)/(2*gv-gu)
    assert num('0.05347') < lam < num('0.05348')
    beta = num('0.061')
    target = PI*(1-10*lam)/15
    print('cosine', C.show())
    print('lambda', lam.show())
    gap('degree 6', 6*beta-2*PI*lam)
    gap('degree 5', 2*PI*lam-5*beta)
    M = 6*g(PI/3)-PI
    q = (1-C)/(1+C)
    gap('area with negative parameter', M-4*q/(1-q*q).sqrt())
    gap('k=0', target+2*beta-M)
    gap('k=3', target-beta-((1-lam)*M-lam*PI))
    r = num('0.92538')
    s = PI-2*r
    a = 2-lam
    bound = 2*a*g(r)+2*g(s)-PI+PI*abs(2*slope(s)-a*slope(r))
    gap('k=1 nonnegative', target+beta-bound)
    for k, m, weights, points in (
        (1, 2-lam, (2-lam, num(2)), ('1.53053', '1.87588')),
        (2, 2-2*lam, (2-lam, 2-lam), ('1.88598', '1.88598')),
    ):
        bound = PI*(m/2-1)
        for w, x in zip(weights, points, strict=True):
            r = num(x)
            bound += w*g(r)-m*r/2+PI*abs(w*slope(r)-m/2)
        gap('k='+str(k)+' with negative parameter', target-beta*(k-2)-bound)
    # The k=2 exact tangent identity uses the defining quotient of lambda.
    # Equality is never inferred from overlapping numerical intervals.


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def delta(u, v):
    return tuple(x-y for x, y in zip(u, v, strict=True))


def cross(u, v):
    return tuple(u[i]*v[j]-u[j]*v[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def geometry():
    # Twice the unnormalized Cartesian coordinates in the basis 1, sqrt(5).
    raw = []
    for group in (0, 1):
        for i, j in product((-1, 1), repeat=2):
            a = ((0, 0), (2*i, 0), (j, j)) if not group else (
                (0, 0), (i, i), (-j, j))
            raw.extend(a[m:]+a[:m] for m in range(3))
    raw.extend(tuple((2*x, 0) for x in t) for t in product((-1, 1), repeat=3))

    def exact(i, j):
        aa, ab = zip(*raw[i])
        ba, bb = zip(*raw[j])
        return dot(aa, ba)+5*dot(ab, bb), dot(aa, bb)+dot(ab, ba)

    pts = []
    for i, p in enumerate(raw):
        assert exact(i, i) == ((10, 2) if i < 12 else (12, 0))
        v = tuple(a+b*RT5 for a, b in p)
        length = dot(v, v).sqrt()
        pts.append(tuple(x/length for x in v))
    assert len(pts) == 32
    # Classify EVERY triple by signs against the other 29 points. Mixed signs
    # can be certified as soon as one strictly positive and one negative appear.
    degree, mixed, facets = [0]*32, 0, 0
    for tri in combinations(range(32), 3):
        i, j, k = tri
        N = cross(delta(pts[j], pts[i]), delta(pts[k], pts[i]))
        d = dot(N, pts[i])
        neg = pos = False
        ambiguous = False
        for l, p in enumerate(pts):
            if l in tri:
                continue
            val = dot(N, p)-d
            if val > 0:
                pos = True
            elif val < 0:
                neg = True
            else:
                ambiguous = True
            if pos and neg:
                break
        if pos and neg:
            mixed += 1
            continue
        assert not ambiguous and (pos != neg)
        assert (d < 0 if pos else d > 0)  # origin strictly on the interior side
        h = (-d if pos else d)/dot(N, N).sqrt()
        assert num('0.92260219454398946') < h < num('0.92260219454398948')
        assert i < 12 <= j < k
        assert exact(i, j) == exact(i, k) == (6, 2)
        assert exact(j, k) == (0, 4)
        facets += 1
        for l in tri:
            degree[l] += 1
    assert facets == 60 and mixed == 4900
    assert degree == [5]*12+[6]*20
    print('planes:', mixed, 'mixed,', facets, 'strict facets, degrees 12x5 + 20x6')


def algebra():
    # Ring reduction in Q[t]/(t^2-5/9), t=sqrt(5)/3.
    # Here p=s^2, D=1+t-2p, U=A^2. Verify the coefficients of 1 and s
    # separately in D*(2+(1-s)*U) = (3+t-4*s)*(1+s).
    def mul(a, b):
        return (a[0]*b[0]+Fraction(5, 9)*a[1]*b[1],
                a[0]*b[1]+a[1]*b[0])

    def add(*args):
        return tuple(sum(column) for column in zip(*args, strict=True))

    p = Fraction(1, 3), Fraction(2, 5)
    U = 5, -6
    D = add((1, 1), mul((-2, 0), p))
    assert mul((3, 0), mul(p, U)) == (1, 0)
    assert mul(D, add((2, 0), U)) == add((3, 1), mul((-4, 0), p))
    assert mul(D, U) == (1, -1)
    # p is the normalized square of the cross-type dot product.
    assert mul((120, 72), p) == mul((6, 6), (6, 6))
    s = ((1+2/RT5)/3).sqrt()
    t = RT5/3
    assert 1+t-2*s*s > 0 and 3+t-4*s > 0
    print('exact squared height: both radical identities PASS')


if __name__ == '__main__':
    algebra()
    geometry()
    margins()
    print('PASS independent 32-direction audit')
