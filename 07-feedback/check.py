"""Fixed point interval certificate. Python 3.10+, no floating point."""
from math import factorial
if not __debug__:
    raise RuntimeError("Enable assertions")
S = 10**24
r = 15*S//1000
l = S//100
hmax = 6*S//1000
lo, hi = 84856*S//100000, 86856*S//100000
assert 2*6**16*S < factorial(16)*100**16
assert 2*3**49*S < factorial(49)


def enclose(v):
    """tanh(v/(2*S)), scaled by S. Horner exp truncation with directed floors."""
    if v < 0:
        a, b = enclose(-v)
        return -b, -a
    assert v <= 3*S
    small = (v*100 <= 6*S)
    e = S
    for i in range(15 if small else 48, 0, -1):
        e = S + (e*v)//(i*S)
    E = e + (3 if small else 32)
    return S*(e-S)//(e+S), (S*(E-S)+E+S-1)//(E+S)


def lower(x, h, n=1):
    for _ in range(n):
        x = enclose(3*x+2*h)[0]
    return x


assert lower(lo, -hmax) > lo and enclose(3*hi+2*hmax)[1] < hi
assert lower(r, -hmax) > r and lower(r, -hmax, 19) > lo
assert lower(l, -49*S//10000) > l and enclose(3*l-S//100)[1] < l
assert lower(0, 49*S//10000, 3) > r
assert lower(-l, 55*S//10000, 21) > lo


def basin(h, n):
    # Count forced positive and forced negative exits. Active intervals
    # track every remaining prefix with no merging or sampling.
    active = [(l, l)]
    neg = pos = 0
    for _ in range(n):
        pos, neg = 2*pos, 2*neg
        new = []
        for a, b in active:
            for shift in (-2*h, 2*h):
                x = enclose(3*a+shift)[0]
                y = enclose(3*b+shift)[1]
                if x >= r:
                    pos += 1
                elif y <= -r:
                    neg += 1
                else:
                    assert -r < x <= y < r
                    new.append((x, y))
        active = new
    assert neg + pos + len(active) == 2**n
    return neg, neg+len(active)


for v in [5563540, 5563541]:
    a, b = basin(v*S//10**9, 44)
    print("h in billionths", v, "negative count bounds", a, b, "denominator", 2**44)
    if v == 5563540:
        assert b == 175921850321 and 100*b < 2**44
    else:
        assert a == 175922217123 and 100*a > 2**44
print("Certified strict threshold bracket")
