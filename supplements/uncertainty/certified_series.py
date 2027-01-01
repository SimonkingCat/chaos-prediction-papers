"""Outward-rounded Taylor recheck of the R82 three-body example, Python 3.10+."""
from fractions import Fraction as Q
from math import isqrt

S = 1 << 160
N = 52
T = Q(1, 64)
R = 2*T
MU = (1, 2, 3)
D = Q(373, 500)
EPS = Q(1, 2000)
ZERO = (0, 0)
ONE = (S, S)


# An integer pair (l, h) contains all reals between l/S and h/S.
def enc(q):
    return int((q*S)//1), -int((-q*S)//1)


def add(*args):
    return sum(a for a, _ in args), sum(b for _, b in args)


def neg(a):
    return -a[1], -a[0]


def factor(a, p, q=1):
    assert q > 0
    if p < 0:
        return factor(neg(a), -p, q)
    return p*a[0]//q, -((-p*a[1])//q)


def mul(a, b):
    prod = [u*v for u in a for v in b]
    return min(prod)//S, -((-max(prod))//S)


def div(a, b):
    assert b[0] > 0
    return (min(u*S//v for u in a for v in b),
            -min(-u*S//v for u in a for v in b))


def sqrt_enc(a):
    assert a[0] > 0
    return isqrt(a[0]*S), 1+isqrt(a[1]*S-1)


def conv(a, b, n, start=0, stop=None):
    if stop is None:
        stop = n+1
    return add(*(mul(a[k], b[n-k]) for k in range(start, stop)))


def coeffs(delta_sign, nu_sign, j):
    """Inertial coordinates, with q1(0)=q1'(0)=0, time variable u=t/T."""
    r, v = Q(3, 4)+Q(delta_sign, 2500), Q(-1, 4)+Q(nu_sign, 100)+Q(j, 64)
    q = ((0, 0, 0), (r, 0, 0), (0, 1, 0))
    w = ((0, 0, 0), (v, Q(1, 5), Q(1, 7)), (Q(1, 3), 0, Q(-1, 6)))
    pairs = ((0, 1), (0, 2), (1, 2))
    assert 16*R <= r and 64*sum(MU)*R**2 <= r**3 and r < 1
    for i, k in pairs:
        assert sum((w[i][l]-w[k][l])**2 for l in range(3)) <= 1
    a = [[[enc(q[i][l]), enc(T*w[i][l])] for l in range(3)] for i in range(3)]
    z = [[[] for _ in range(3)] for _ in pairs]
    sq, d, cube, f = ([[] for _ in pairs] for _ in range(4))
    for n in range(N+1):
        acc = [[ZERO]*3 for _ in range(3)]
        for e, (i, k) in enumerate(pairs):
            for l in range(3):
                z[e][l].append(add(a[k][l][n], neg(a[i][l][n])))
            sq[e].append(add(*(conv(c, c, n) for c in z[e])))
            ds = d[e]
            if n == 0:
                ds.append(sqrt_enc(sq[e][0]))
            else:
                ds.append(div(add(sq[e][n], neg(conv(ds, ds, n, 1, n))), factor(ds[0], 2)))
            if n+2 > N:
                continue
            cube[e].append(conv(ds, sq[e], n))
            f[e].append(div(add(ONE if n == 0 else ZERO, neg(conv(cube[e], f[e], n, 1))),
                            cube[e][0]))
            for l in range(3):
                g = conv(z[e][l], f[e], n)
                acc[i][l] = add(acc[i][l], factor(g, MU[k]))
                acc[k][l] = add(acc[k][l], factor(g, -MU[i]))
        if n+2 <= N:
            for i in range(3):
                for l in range(3):
                    a[i][l].append(factor(acc[i][l], 1, 64**2*(n+1)*(n+2)))
    return d


# Cauchy bound from ../analytic/Local.md: |[u^n] distance| <= (1/6) 2^(-n) for n>=1.
TAIL = enc(Q(1, 6*2**N))[1]
DTAIL = (N+2)*TAIL


def derivative(series):
    terms = [factor(series[1], 1)]
    for i in range(2, N+1):
        l, h = factor(series[i], i)
        terms.append((min(0, l), max(0, h)))
    return add(*terms, (-DTAIL, DTAIL))


def eval_at(series, t):
    assert 0 <= t <= T
    y = ZERO
    u = enc(t/T)
    for a in reversed(series):
        y = add(a, mul(u, y))
    return add(y, (-TAIL, TAIL))


def bracket(series, target, direction):
    """Isolate a monotone crossing on a dyadic grid. Both signs must be strict."""
    def sign(t):
        a, b = factor(add(eval_at(series, t), neg(enc(target))), direction)
        if b < 0:
            return -1
        if a > 0:
            return 1
        return 0
    lo, hi = Q(0), T
    for _ in range(34):
        mid = (lo+hi)/2
        s = sign(mid)
        if s < 0:
            lo = mid
        elif s > 0:
            hi = mid
        else:
            break
    assert sign(lo) < 0 and sign(hi) > 0 and hi-lo <= Q(1, 2**39)
    return lo, hi


def out(lo, hi, places=14):
    """Decimal enclosure, rounded outwards, no binary floating point."""
    assert 0 <= lo <= hi < 1
    m = 10**places
    return f'[0.{lo*m//1:0{places}d}, 0.{-((-hi*m)//1):0{places}d}]'


def distance_text(v):
    return out(Q(v[0], S), Q(v[1], S))


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('Self-contained inertial Taylor check. Degree', N, 'fraction bits', S.bit_length()-1)
    print('Uniform distance tail <=', Q(TAIL, S), 'on [0,1/64]')
    assert Q(TAIL, S) < Q(4, 10**17)
    passive, hits = {}, {}
    tests = [(-1, -1, 'low', 6), (0, 0, 'center', 3), (1, 1, 'high', 1),
             (-1, 1, 'low position / high velocity', 4),
             (1, -1, 'high position / low velocity', 2)]
    for s, v, label, expected in tests:
        ok = []
        for j in range(9):
            x, y, z = coeffs(s, v, j)
            # d13(0), d23(0) >= 1. Their changes are bounded by rho/6 < 1/6.
            assert min(y[0][0], z[0][0]) >= S and 1-Q(1, 6) > D
            assert derivative(x)[1] < 0
            end = eval_at(x, T)
            if j == 0:
                lo, hi = bracket(x, D, -1)
                if s == v:
                    passive[s] = x
                    hits[s] = lo, hi
                print(label, 'first contact', out(lo, hi), 'exact endpoints', lo, hi)
                print(label, 'd12(T)', distance_text(end))
            if end[0] > D*S:
                ok.append(j)
            else:
                assert end[1] < D*S
            if j in (expected-1, expected):
                print(label, 'immediate cost', j, 'd12(T)', distance_text(end))
        assert ok == list(range(expected, 9))
        print(label, 'safe immediate costs', ok)
    (a, b), (c, d) = hits[-1], hits[1]
    print('First-contact midpoint', out((a+c)/2, (b+d)/2))
    print('First-contact half-spread', out((c-b)/2, (d-a)/2))
    width = [factor(add(a, neg(b)), 1, 2)
             for a, b in zip(passive[1], passive[-1], strict=True)]
    assert derivative(width)[0] > 0
    lo, hi = bracket(width, EPS, 1)
    print('Endpoint half-spread reaches 1/2000 in', out(lo, hi), 'exact endpoints', lo, hi)
    print('Endpoint half-spread at T', distance_text(eval_at(width, T)))
    print('PASS 45 immediate-pulse trajectories and six strict root brackets.')


if __name__ == '__main__':
    main()
