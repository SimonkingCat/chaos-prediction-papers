"""Exact three-body Taylor coefficients (derivatives divided by factorials).

Assume compatible, real and collision-free data. Use Fraction or int inputs,
with rational initial distances. See Local.md for the general real-data proof.
"""
from fractions import Fraction as F
from math import comb, isqrt


def number(x):
    if not isinstance(x, (int, F)):
        raise TypeError("use integers or fractions")
    return F(x)


def vector(*xs):
    return tuple(map(number, xs))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def scale(a, s):
    return tuple(x*s for x in a)


def minus(a, b):
    return plus(a, scale(b, -1))


def add(vs):
    it = iter(vs)
    result = next(it)
    for v in it:
        result = plus(result, v)
    return result


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def gram(xs):
    return tuple(tuple(dot(x, y) for y in xs) for x in xs)


def root(s):
    if s <= 0:
        raise ValueError("positive squared range required")
    r = F(isqrt(s.numerator), isqrt(s.denominator))
    if r*r != s:
        raise ValueError("initial range outside rational implementation")
    return r


def distance_next(s, d):
    n = len(d)
    if n == 0:
        return root(s[0])
    return (s[n] - sum(d[i]*d[n-i] for i in range(1, n))) / (2*d[0])


def invcube_next(s, f):
    n = len(f)
    if n == 0:
        return root(s[0])**-3
    return -sum((2*n+k)*s[k]*f[n-k] for k in range(1, n+1)) / (2*n*s[0])


def relative(K, mu, order):
    """Return (squared ranges, ranges, x, y). mu_i = G*m_i.

    x,y are series of 4-vectors in the formal basis (x0,y0,vx0,vy0).
    K is the Gram matrix of those four vectors, possibly singular.
    """
    if not isinstance(order, int) or order < 1:
        raise ValueError("positive integer order required")
    m1, m2, m3 = map(number, mu)
    if min(m1, m2, m3) <= 0:
        raise ValueError("positive masses required")
    K = tuple(tuple(map(number, r)) for r in K)
    if len(K) != 4 or any(len(r) != 4 for r in K) or K != tuple(zip(*K)):
        raise ValueError("a symmetric 4 by 4 matrix is required")
    x = [vector(1,0,0,0), vector(0,0,1,0)]
    y = [vector(0,1,0,0), vector(0,0,0,1)]
    s, d, f, z, kz = ([[] for _ in range(3)] for _ in range(5))
    for n in range(order+1):
        for i, v in enumerate((x[n], y[n], minus(y[n], x[n]))):
            z[i].append(v)
            kz[i].append(tuple(dot(row, v) for row in K))
            s[i].append(sum(dot(z[i][k], kz[i][n-k]) for k in range(n+1)))
            d[i].append(distance_next(s[i], d[i]))
            f[i].append(invcube_next(s[i], f[i]))
        if n+2 <= order:
            p, q, r = (add(scale(z[i][k], f[i][n-k]) for k in range(n+1))
                       for i in range(3))
            a = add((scale(p, -(m1+m2)), scale(q, -m3), scale(r, m3)))
            b = add((scale(p, -m2), scale(q, -(m1+m3)), scale(r, -m2)))
            x.append(scale(a, F(1, (n+1)*(n+2))))
            y.append(scale(b, F(1, (n+1)*(n+2))))
    return s, d, x, y


def polar(s, n):
    a, c, w = (number(r[n]) for r in s)
    return a, (a+c-w)/2, c


def assemble(S, Q, C, beta):
    a, b, d = S
    u, v, w = Q
    l, m, n = C
    return (vector(a,b,u,v-beta), vector(b,d,v+beta,w),
            vector(u,v+beta,l,m), vector(v-beta,w,m,n))


def plane_cross(S, Q, beta):
    """Upper triangular entries of (Q+beta*J)^T S^(-1) (Q+beta*J)."""
    a, b, c = S
    u, v, w = Q
    det = a*c-b*b
    def entry(r, s):
        return (r[0]*(c*s[0]-b*s[1]) + r[1]*(a*s[1]-b*s[0]))/det
    h, k = (u, v+beta), (v-beta, w)
    return entry(h,h), entry(h,k), entry(k,k)


def gram_from_jet(s, mu, dimension):
    """Rows of s are squared-distance Taylor coefficients, including constants.

    Assumes physical realizability. Returns a matrix for the mutual distances,
    not necessarily a physical lift in the homographic branch.
    """
    if dimension not in (2,3):
        raise ValueError("dimension 2 or 3 required")
    order = 3 if dimension == 2 else 5
    if len(s) != 3 or any(len(row) != order+1 for row in s):
        raise ValueError("supply exactly 3 or 5 orders above constants")
    s = [list(map(number, row)) for row in s]
    S = polar(s, 0)
    Q = scale(polar(s, 1), F(1,2))
    # With trial C=0, coefficient two is just the force term.
    u = relative(assemble(S, Q, (0,0,0), 0), mu, 2)[0]
    C = minus(polar(s, 2), polar(u, 2))
    def matrix(b):
        return assemble(S, Q, C, b)
    split = next((j for j in range(3) if len({r[j] for r in s}) > 1), None)
    if split is None:
        result, mode = matrix(0), "homographic"
    elif dimension == 2 and split > 0:
        if split != 1:
            raise ValueError("impossible compatible planar jet")
        def project(D):
            a, b, c = S
            tr = (c*D[0]-2*b*D[1]+a*D[2])/(a*c-b*b)
            return minus(D, scale(S, tr/2))
        Y = project(minus(C, plane_cross(S, Q, 0)))
        H = scale(minus(plane_cross(S,Q,1), plane_cross(S,Q,-1)), F(1,2))
        i = next(i for i, h in enumerate(H) if h)
        result, mode = matrix(Y[i]/H[i]), "plane-Schur"
    else:
        n = split+3
        s0, s1 = (relative(matrix(b), mu, n)[0] for b in (0,1))
        i = next(k for k in range(3) if s0[k][n] != s1[k][n])
        beta = (s[i][n]-s0[i][n])/(s1[i][n]-s0[i][n])
        result, mode = matrix(beta), "split-"+str(split)
    if relative(result, mu, order)[0] != s:
        raise ValueError("jet fails algebraic cross-check")
    return result, mode


def position(x, basis):
    """Evaluate a formal 4-vector coefficient x using actual initial vectors."""
    return add(scale(v, b) for v, b in zip(basis, x, strict=True))


def rate_bound(rho, vmax, mu_sum, R):
    """Check a conservative radius using only rational comparisons."""
    rho, vmax, mu_sum, R = map(number, (rho,vmax,mu_sum,R))
    return min(rho, mu_sum, R) > 0 and vmax >= 0 and (
        16*vmax*R <= rho and 64*mu_sum*R**2 <= rho**3)


def tail(rho, ratio, degree):
    """Uniform absolute bound for each distance, |t|<=ratio*R."""
    rho, ratio = number(rho), number(ratio)
    if rho <= 0 or not 0 <= ratio < 1 or degree < 0:
        raise ValueError("require positive rho, 0 <= ratio < 1, degree >= 0")
    return rho*ratio**(degree+1)/(6*(1-ratio))


def minimum_bounds(d, T, rho, R):
    """Assumes certified R and d from relative(). Bound minimum on [0,T]."""
    T, rho, R = map(number, (T,rho,R))
    if not 0 <= T < R:
        raise ValueError("require 0 <= T < R")
    N = len(d[0])-1
    if len(d) != 3 or any(len(row) != N+1 for row in d):
        raise ValueError("expected three rows of equal length")
    E = tail(rho, T/R, N)
    def bern(row, i):
        return sum(row[k]*T**k*F(comb(i,k),comb(N,k)) for k in range(i+1))
    lo = min(bern(row,i) for row in d for i in range(N+1))-E
    hi = min(bern(row,i) for row in d for i in (0,N))+E
    return max(F(0),lo), hi
