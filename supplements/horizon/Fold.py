"""R93. Certified Chebyshev bounds via rational enclosures, no floating point.

Use integer or fractional arguments. The budget controls a single upward
clipped shift of the unknown state at a fixed date. See Fold.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


def _q(x):
    if type(x) not in (int, str, Q):
        raise ValueError("expected an exact rational")
    return Q(x)


def _check(h, a, N):
    h, a = _q(h), _q(a)
    if type(N) is not int or N < 0 or not 0 <= h <= 1 or not 0 < a < 1:
        raise ValueError("need 0 <= h <= 1, 0 < a < 1, N >= 0 integer")
    return h, a


def _atan(d):
    # Odd final index 41 yields a lower bound. Add the next term for the upper.
    v = sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(42))
    return v, v + Q(1, 85*d**85)


def _pi():
    A, B = _atan(5)
    C, D = _atan(239)
    # Machin identity. Round outward to avoid needlessly large powers.
    den = 10**52
    return Q((16*A-4*D)*den // 1, den), Q(-((4*C-16*B)*den // 1), den)


PI_LO, PI_HI = _pi()


def _cos(x, last):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(last+1))


@lru_cache(maxsize=4096)
def _cospi(t):
    if t == 0:
        return Q(1), Q(1)
    if t == Q(1, 2):
        return Q(0), Q(0)
    if t > Q(1, 2):
        a, b = _cospi(1-t)
        return -b, -a
    # Cosine decreases on this whole argument interval. From index 1 onward
    # absolute terms decrease, so partial sums ending at 19/18 straddle it.
    l, u = _cos(PI_HI*t, 19), _cos(PI_LO*t, 18)
    scale = 10**30
    return Q(l*scale // 1, scale), Q(-(-u*scale // 1), scale)


def bounds(h, a, N, k):
    """Return ((E_lo,E_hi), (C_lo,C_hi)) at k. None cost means past guard."""
    h, a = _check(h, a, N)
    if type(k) is not int or not 0 <= k <= N:
        raise ValueError("date must be in 0..N")
    r = min(Q(1), 4**k*h)
    z, Z = _cospi(r)
    forecast = (1-Z)/2, (1-z)/2
    if r > a:
        return forecast, None
    if h*4**N <= a:
        return forecast, (Q(0), Q(0))
    w, W = _cospi(a/4**(N-k))
    return forecast, (max(Q(0), w-Z), W-z)


def deadline(h, a, N, B):
    """Return a certified range for the last feasible date, -1 if none."""
    h, a = _check(h, a, N)
    B = _q(B)
    if B < 0:
        raise ValueError("negative budget")
    if h*4**N <= a:
        return N, N
    if B == 0:
        return -1, -1
    def last(idx):
        lo, hi = -1, N+1
        while hi-lo > 1:
            k = (lo+hi)//2
            cost = bounds(h, a, N, k)[1]
            if cost is not None and cost[idx] <= B:
                lo = k
            else:
                hi = k
        return lo
    return last(1), last(0)


def _show(interval):
    if interval is None:
        return "unsafe before action"
    return "["+", ".join(str(x) for x in interval)+"]"


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    h, a, N = Q(1, 4096), Q(1, 2), 7
    print("phase 1/4096, safety z >= 0, N=7")
    for k in range(N+1):
        f, c = bounds(h, a, N, k)
        print(k, "forecast", _show(f), "cost", _show(c))
        assert (f[1] <= Q(1, 2)) == (k <= 5) == (c is not None)
    assert deadline(h,a,N,"1/50") == (4,4)
    assert deadline(h,a,N,"3/10") == (5,5)
    assert deadline(h,a,N,0) == (-1,-1)
    assert deadline(0,a,N,0) == (N,N)
    assert deadline(a/4**N,a,N,0) == (N,N)
    assert deadline(1,a,N,2) == (-1,-1)
    assert deadline(a,a,0,0) == (0,0)
    assert bounds(h,a,N,6) == ((1,1),None)
    print("PASS budget 1/50 -> 4, budget 3/10 -> 5, endpoints and zero budget")
    count = 0
    for h in (Q(1,4096),Q(1,2048),Q(1,1000),Q(1,256),Q(1,17),Q(1,4)):
        for a in (Q(1,4),Q(1,2),Q(7,8),Q(31,32)):
            for N in range(1,9):
                prev = None
                for k in range(N+1):
                    f, c = bounds(h,a,N,k)
                    if c is None:
                        break
                    if prev is not None and prev[1]:
                        assert 6*prev[1] < c[0] <= c[1] < 16*prev[0]
                        count += 1
                    prev = c
    print("PASS strict adjacent cost bounds on", count, "positive pairs")


if __name__ == "__main__":
    main()
