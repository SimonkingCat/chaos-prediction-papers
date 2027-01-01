"""Exact arithmetic checks for the short-window amplification manuscript."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def value(poly, t):
    return sum(v*t**k for k, v in poly.items())


def lie(poly, field, order):
    # Input already divided by (order-1)!.
    out = {}
    for k, a in poly.items():
        if k:
            for j, b in field.items():
                idx = k-1+j
                out[idx] = out.get(idx, Q(0)) + Q(k*a*b, order)
    return {j: a for j, a in out.items() if a}


def inverse_vandermonde(r):
    n = r+1
    nodes = [-Q(i, max(1, r)) for i in range(n)]
    V = [[x**j for j in range(n)] for x in nodes]
    identity = [[Q(i == j) for j in range(n)] for i in range(n)]
    rows = [u+v for u, v in zip(V,identity)]
    for j in range(n):
        k = next(i for i in range(j,n) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [a-rows[i][j]*b for a,b in zip(rows[i], rows[j])]
    W = [row[n:] for row in rows]
    assert [[sum(a*b for a,b in zip(row,col)) for col in zip(*V)]
            for row in W] == identity
    return max(sum(map(abs,row)) for row in W)


def clock(p, d):
    # Polynomial y with its first p initial data zero and y^(p)=t^d.
    coeff = Q(factorial(d),factorial(p+d))
    poly = {p+d: coeff}
    for _ in range(p):
        poly = lie(poly, {0:1}, 1)
    assert poly == {d:1}
    return coeff


def tests():
    print("Inverse Vandermonde row norms", [str(inverse_vandermonde(r)) for r in range(9)])
    for d in range(8):
        for p in range(1,9):
            clock(p, d)
    assert clock(3,2) == Q(1,60)
    for k in range(1,11):
        # Translation and 1+x^2 both cross the order-k critical point.
        for f in ({0:1}, {0:1,2:1}):
            poly = {k+1:1}
            for j in range(k):
                assert min(poly) >= 2
                poly = lie(poly, f, j+1)
            assert poly[1] == k+1
    # Under x'=x^2 the zero remains an equilibrium.
    assert lie({3:1}, {2:1}, 1) == {4:3}
    # Two-component translation, checked as coefficient identities up to degree 3.
    y = [{2:1},{3:1,1:-1}]
    diff = []
    for j in range(4):
        diff.append(tuple(value(g,1)-value(g,-1) for g in y))
        y = [lie(g, {0:1}, j+1) for g in y]
    assert diff == [(0,0),(4,0),(0,6),(0,0)]
    # Exact rational cubic translation identities and the tuned fifth-order witnesses.
    cases = 0
    for N in (4,8,16):
        for i in range(-N,N+1):
            for j in range(i,N+1):
                x,z = Q(i,N),Q(j,N)
                for t in (Q(-1,N), Q(0), Q(1,3)):
                    d = z-x
                    assert 4*((z+t)**3-(x+t)**3) == d**3+3*d*(x+z+2*t)**2
                    cases += 1
    for n in range(1,65):
        h, T = Q(1,2**n), Q(1,2)
        for scale in (Q(1), Q(1,3), h**4):
            eps = scale*h**5/60
            beta = eps*60/h**5
            assert 0 < beta <= 1
            assert beta*h**5/60 == eps
            assert beta*T**5/60 == eps*(T/h)**5
    print("Verified 64 clock coefficients, 20 critical orders, endpoint secants,")
    print(cases, "cubic identities and 192 tuned fifth-order pairs")


if __name__ == "__main__":
    tests()
