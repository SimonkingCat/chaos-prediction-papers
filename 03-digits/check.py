"""Exact shift-by-shift verification of the digit recursion for refinement."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def digit(x):
    if abs(x) <= Q(1, 4):
        return 0, 4*x
    if Q(1, 2) <= abs(x) <= 1:
        e = 1 if x > 0 else -1
        return e, 4*x-3*e
    raise ValueError("outside the difference set")


def classify(sigma):
    x = 6*sigma
    seen = {}
    depth = zeros = terms = 0
    while x not in seen:
        if not x:
            return "quadratic coefficient", Q(terms, 24)/sigma
        if abs(x) == 1:
            return "contact", 2
        seen[x] = depth, zeros, terms
        e, x = digit(x)
        terms += (2**zeros)*((e == 0) + 2*(e*x < 0))
        zeros += (e == 0)
        depth += 1
    start, before, past = seen[x]
    period = depth-start
    if zeros > before:
        return "power", 2-Q(zeros-before, 2*period)
    return "log coefficient", Q(terms-past, 24*period)/sigma


@lru_cache(None)
def area(x):
    """Integral from 0 to x of min(1,dist(t,K)). Total on [0,1] is 1/14."""
    total = Q(1, 14)
    if x < 0:
        return -x*x/2 if x >= -1 else x+Q(1, 2)
    if x > 1:
        return total-area(1-x)
    seen = {}
    c, b = Q(0), Q(1)
    while x not in seen:
        seen[x] = c, b
        if x > Q(1, 2):
            c, b, x = c+b*total, -b, 1-x
        elif x < Q(1, 4):
            b, x = b/16, 4*x
        else:
            return c+b*(total/16+(x-Q(1, 4))**2/2)
    c0, b0 = seen[x]
    return c0+b0*(c-c0)/(b0-b)


@lru_cache(None)
def observed(d, w, phase):
    # Integral of the signed density numerator, no Bayes normalization.
    def primitive(x):
        return area(x-d)-area(x)

    total = Q(0)
    start = (phase-2)*w
    while start <= 1+d+w:
        a, m, b = [primitive(start+k*w/2) for k in (0, 1, 2)]
        total += (abs(m-a)+abs(b-m)-abs(b-a))/2
        start += w
    return total


def recurrence(d, w, phase):
    e, r = digit(d)
    a = abs(r)/4

    def gap(z, left, right):
        def cap(t, limit):
            return t*t if limit is None else t*t-max(0, t-limit/2)**2
        def loss(v):
            x = (z-phase*w) % v
            return min(cap(x, left), cap(v-x, right))
        return loss(w)-loss(w/2)

    def child(start):
        return observed(abs(r), 4*w, (phase-start/w) % 1)/16

    if e == 0:
        return child(0)+child(Q(3, 4))+gap((1+d)/2, a, a)
    score = child(min(d, Q(3, 4)))
    if r < 0:
        z = (Q(1, 4)+d)/2
        score += gap(z, None, a)+gap(1+d-z, a, None)
    return score


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    displacements = [Q(t) for t in ("1/512", "1/64", "1/5", "1/4", "1/2", "3/5",
                     "5/8", "95/128", "383/512", "3/4", "385/512", "4/5", "15/16", "1")]
    count = 0
    for d, w, s in product(displacements, (Q(1, 32), Q(2, 107)),
                           (Q(0), Q(1, 7), Q(1, 2), Q(11, 13))):
        assert observed(d, w, s) == recurrence(d, w, s)
        count += 1
    print("PASS one-step identities at fixed grid origins", count)
    for denom, expected in [(8, 0), (6, 2), (10, Q(5, 6)), (30, Q(7, 4)),
                            (126, Q(5, 3)), (32, Q(4, 3))]:
        law, v = classify(Q(1, denom))
        assert v == expected
        print("1/"+str(denom), law, v)
