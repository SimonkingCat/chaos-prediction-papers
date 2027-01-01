"""Certified log-law peaks for m=q=1, a=1/4, epsilon=2**(-bits).

Uses integer outward rounding. No floating point comparisons decide a claim.
The diameter upper bound allows varying inputs. The peak witness has fixed parameters.
"""
from fractions import Fraction as Q
from math import isqrt


def _check(bits):
    if type(bits) is not int or bits < 64 or bits % 2:
        raise ValueError("use an even integer >= 64")
    return bits // 2 + 1


def _interval(lo, hi, digits):
    """Decimal lower and upper bounds rounded in opposite directions."""
    scale = 10**digits

    def show(k):
        return f"{k // scale}.{k % scale:0{digits}d}"

    return [show((lo * scale) // 1), show(-((-hi * scale) // 1))]


def _bounds(bits, precision=128):
    peak = _check(bits)
    D = 1 << bits
    grid = 1 << precision
    eps = Q(1, D)
    lo = hi = grid
    early = Q(0)
    worst_index = None
    den = 4 * grid * D

    def step(k):
        # grid*(x - x*x/4 + 2*eps*(1-x)) with x=k/grid.
        return (4 * grid * k - k * k) * D + 8 * grid * (grid - k)

    for t in range(peak):
        dz = Q(8 * (1 << (2 * t)), 3 * D) if t < peak - 1 else Q(16, 9) + 2 * eps
        bound = dz * Q(hi, 2 * grid) + (t + 1) * eps
        if bound > early:
            early, worst_index = bound, t
        lo, hi = step(lo) // den, -((-step(hi)) // den)
    if not 0 < early + Q(4**peak, grid * D) < Q(lo, grid) <= Q(hi, grid) < Q(1, 5):
        raise ArithmeticError("peak or dimension separation not certified")
    # The positive root of x*x/4=2*eps*(1-x) is (sqrt(16+8*D)-4)/D.
    k = isqrt((16 + 8 * D) * grid * grid) - 4 * grid
    return (Q(lo, grid), Q(hi, grid)), early, worst_index, (Q(k, D * grid), Q(k + 1, D * grid))


def certify_peak(bits=64, digits=18):
    """Return only proven bounds, raising if the separation test is inconclusive."""
    peak = _check(bits)
    if type(digits) is not int or not 1 <= digits <= 100:
        raise ValueError("invalid decimal precision")
    (lo, hi), early, index, (u, v) = _bounds(bits, max(128, 4 * digits + 32))
    factor = 1 << (bits // 2)
    return {
        "epsilon": f"2^-{bits}",
        "peak_step": peak,
        "radius": _interval(lo, hi, digits),
        "all_earlier_upper": _interval(early, early, digits)[1],
        "largest_earlier_bound_step": index,
        "late_radius": _interval(u, v, digits),
        "late_radius_over_sqrt_epsilon": _interval(u * factor, v * factor, digits),
        "minimum_continuous_dimension": 2,
    }


GRID = 2**180
ROOT = isqrt(15*GRID*GRID)
RATIO = 4-Q(ROOT, GRID)
UPPER = Q(1, 7)
assert Q(0) < RATIO-Q(1, GRID) < RATIO < UPPER


def arc(t, sign):
    """Half-angle parameter t/(1-t). sign=-1 adds pi."""
    if sign not in (-1, 1) or not 0 <= t <= 1:
        raise ValueError("arc")
    a, b = 1-Q(t), Q(t)
    return sign*(a*a-b*b)/(a*a+b*b), sign*2*a*b/(a*a+b*b)


def derivative(t, sign, terms=34):
    x, y = arc(t, sign)
    c, s = Q(1), Q(0)
    value = Q(0)
    power = Q(-2)
    for n in range(1, terms+1):
        c, s = x*c-y*s, y*c+x*s
        power *= -RATIO
        value += power*(n*c-s)/(1+n*n)
    err = 2*(UPPER**(terms+1)/(terms+1) + Q(1, GRID))/(1-UPPER)
    return value-err, value+err


def extremum(sign, bits=70):
    """Unique zero on an arc, bracketed by strict derivative signs."""
    a, b = Q(0), Q(1)
    for _ in range(bits):
        t = (a+b)/2
        lo, hi = derivative(t, sign)
        if lo <= 0 <= hi:
            raise ArithmeticError("unresolved derivative sign")
        if sign*lo > 0:
            a = t
        else:
            b = t
    # Verify both sides independently.
    l, r = derivative(a, sign), derivative(b, sign)
    if not (min(sign*v for v in l) > 0 > max(sign*v for v in r)):
        raise ArithmeticError("invalid bracket")
    return a, b


def log_interval(x, terms=62):
    """Natural log for x>=1 via 2*atanh((x-1)/(x+1))."""
    if x < 1:
        raise ValueError("positive series only")
    w = (Q(x)-1)/(x+1)
    p = w
    total = Q(0)
    for j in range(terms):
        total += 2*p/(2*j+1)
        p *= w*w
    return total, total+2*p/((2*terms+1)*(1-w*w))


def slope(a, b, sign):
    low, high = sorted((arc(a, sign)[0], arc(b, sign)[0]))
    log4 = log_interval(4)
    return (log_interval(8/(4+high))[0]/(16*log4[1]),
            log_interval(8/(4+low))[1]/(16*log4[0]))


def display(lo, hi, digits=18):
    d = 10**digits
    if not 0 < lo < hi < 1:
        raise ArithmeticError("unexpected interval")
    return ["0."+str(k).zfill(digits) for k in (lo*d//1, -((-hi*d)//1))]


def report():
    out = {}
    for sign, name in [(1, "liminf"), (-1, "limsup")]:
        a, b = extremum(sign)
        out[name] = {"half_angle_parameter": [str(a), str(b)],
                     "sign": sign, "slope": display(*slope(a, b, sign))}
    return out



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in (64, 256, 1024, 2048):
        state = certify_peak(k)
        if k == 64:
            assert state["peak_step"] == 33
            assert state["radius"] == ["0.101446604466386195","0.101446604466386196"]
        if k == 2048:
            assert state["peak_step"] == 1025
            assert state["radius"] == ["0.003865819768942708","0.003865819768942709"]
        print("Peak bounds", state)
    result = report()
    assert result["liminf"]["slope"] == ["0.024150871384212838","0.024150871384212839"]
    assert result["limsup"]["slope"] == ["0.040375679657056344","0.040375679657056345"]
    for key, v in result.items():
        print("Logarithmic slope", key, v["slope"])
