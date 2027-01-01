"""R82. Two independent inertial Taylor segments with a velocity jump.
The imported routines provide outward-rounded arithmetic only (Python 3.10+).
"""
from fractions import Fraction as Q
from certified_series import (S, T, MU, D, ONE, ZERO, add, conv, div, enc,
                              factor, mul, neg, out, sqrt_enc)

if not __debug__:
    raise RuntimeError("enable assertions")

RHO = Q(18, 25)
U = Q(3, 2)
R = Q(3, 100)
ACC = 35
M = Q(ACC, 2)*R**2
PAIRS = ((0, 1), (0, 2), (1, 2))
EXP = 60
GRID = 2**EXP
FIRST, SECOND = 44, 68
assert MU == (1, 2, 3) and T == Q(1, 64) and D == Q(373, 500)
assert 16*U*R <= RHO and 64*sum(MU)*R**2 <= RHO**3
assert 3*sum(MU)/RHO**2 < ACC


def edge(x, i, k):
    return [add(b, neg(a)) for a, b in zip(x[i], x[k], strict=True)]


def square(z):
    return add(*(mul(t, t) for t in z))


def validate(q, v):
    for i, k in PAIRS:
        assert square(edge(q, i, k))[0] >= RHO**2*S
        assert square(edge(v, i, k))[1] <= U**2*S


def series(q, v, N):
    """Inertial q coefficients in u = elapsed time / T.
    A second recurrence for f=s^(-3/2) uses 2 s f' + 3 s' f = 0.
    """
    validate(q, v)
    a = [[[q[i][l], factor(v[i][l], 1, 64)] for l in range(3)] for i in range(3)]
    z = [[[] for _ in range(3)] for _ in PAIRS]
    s, f = ([[] for _ in PAIRS] for _ in range(2))
    for n in range(N-1):
        acc = [[ZERO]*3 for _ in range(3)]
        for e, (i, k) in enumerate(PAIRS):
            for l in range(3):
                z[e][l].append(add(a[k][l][n], neg(a[i][l][n])))
            s[e].append(add(*(conv(c, c, n) for c in z[e])))
            if n == 0:
                f[e].append(div(ONE, mul(s[e][0], sqrt_enc(s[e][0]))))
            else:
                num = add(*(factor(mul(s[e][m], f[e][n-m]), -2*n-m)
                            for m in range(1, n+1)))
                f[e].append(div(num, factor(s[e][0], 2*n)))
            for l in range(3):
                g = conv(z[e][l], f[e], n)
                acc[i][l] = add(acc[i][l], factor(g, MU[k]))
                acc[k][l] = add(acc[k][l], factor(g, -MU[i]))
        for i in range(3):
            for l in range(3):
                a[i][l].append(factor(acc[i][l], 1, 64**2*(n+1)*(n+2)))
    return a


def tails(t, n):
    r = t/R
    assert 0 <= r < 1 and n >= 1
    return M*r**(n+1)/(1-r), M/R*r**n*((n+1)-n*r)/(1-r)**2


def at(a, t, velocity=False):
    n = len(a[0][0])-1
    err = enc(tails(t, n)[int(velocity)])[1]
    u = enc(t/T)

    def coordinate(poly):
        y = ZERO
        for i in range(n, int(velocity)-1, -1):
            p = factor(poly[i], 64*i) if velocity else poly[i]
            y = add(p, mul(y, u))
        return add(y, (-err, err))

    return [[coordinate(p) for p in row] for row in a]


def initial():
    r = Q(3, 4)-Q(1, 2500)
    w = Q(-1, 4)-Q(1, 100)
    q = ((0, 0, 0), (r, 0, 0), (0, 1, 0))
    v = ((0, 0, 0), (w, Q(1, 5), Q(1, 7)), (Q(1, 3), 0, Q(-1, 6)))
    return series(*([[enc(a) for a in row] for row in mat] for mat in (q, v)), FIRST)


def margin(a, j, tick):
    tau = Q(tick, GRID)
    assert Q(77349, 2**25) <= tau <= Q(189022, 2**25)
    q, v = at(a, tau), at(a, tau, True)
    v[1][0] = add(v[1][0], enc(Q(j, 64)))
    b = series(q, v, SECOND)
    q_end = at(b, T-tau)
    low, high = sqrt_enc(square(edge(q_end, 0, 1)))
    assert Q(high-low, S) < Q(1, 10**23)
    return Q(low, S)-D, Q(high, S)-D


def isolate(a, j, start):
    """Secant only proposes ticks. Acceptance requires strict interval signs."""
    lo, hi = start << (EXP-25), (start+1) << (EXP-25)
    pos, negv = margin(a, j, lo)[0], margin(a, j, hi)[1]
    assert pos > 0 > negv
    for _ in range(10):
        if hi-lo == 1:
            break
        m = lo + (hi-lo)*pos//(pos-negv)
        m = max(lo+1, min(hi-1, m))
        l, h = margin(a, j, m)
        if l > 0:
            lo, pos = m, l
        elif h < 0:
            hi, negv = m, h
        else:
            raise ArithmeticError("unresolved sign")
    assert hi-lo == 1 and pos > 0 > negv
    print("j =", j, "ticks", lo, hi, "time", out(Q(lo, GRID), Q(hi, GRID), 19))
    print("  lower tick surplus >", ((pos*10**24)//1)-1, "x 10^-24")
    print("  upper tick deficit >", ((-negv*10**24)//1)-1, "x 10^-24")
    return lo, hi


def main():
    print("Two-segment inertial check, degrees", FIRST, SECOND, "time denominator", GRID)
    times = [Q(189022, 2**25), T-Q(77349, 2**25)]
    for err in (*tails(times[0], FIRST), tails(times[1], SECOND)[0]):
        print("Uniform Taylor tail <=", -((-err*10**35)//1), "x 10^-35")
    a = initial()
    roots = [isolate(a, j, k) for j, k in ((6, 77349), (7, 141154), (8, 189021))]
    assert roots[0][1] < roots[1][0] < roots[1][1] < roots[2][0] < roots[2][1] < GRID//128
    print("PASS all coarse signs and adjacent fine signs. Every endpoint width < 10^-23.")


if __name__ == '__main__':
    main()
