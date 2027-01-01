"""Exact optimal 32-direction covering threshold on S^2; uses bits.py.
The k=2 equality is an identity proved in Upper32.md, not a numerical test.
"""
from itertools import combinations, product
from bits import I, Q, PI, g, gp, trig, maxarea


def covered():
    """Exact dot products in Z[phi], phi^2=phi+1. No normalizing roots needed."""
    def dot(a, b):
        xx = sum(i * k + j * l for (i, j), (k, l) in zip(a, b))
        yy = sum(i * l + j * k + j * l for (i, j), (k, l) in zip(a, b))
        return xx, yy

    def positive(x, y):
        # 2(x + y phi) = (2x+y) + y sqrt(5).
        a = 2*x + y
        if y == 0:
            return a > 0
        if y > 0:
            return a >= 0 or 5*y*y > a*a
        return a > 0 and a*a > 5*y*y

    def le(u, v):
        return not positive(u[0]-v[0], u[1]-v[1])

    P = []
    H = [tuple((e, 0) for e in signs) for signs in product((-1, 1), repeat=3)]
    for e, f in product((-1, 1), repeat=2):
        for book, w in [(P, ((0, 0), (e, 0), (0, f))),
                        (H, ((0, 0), (0, e), (-f, f)))]:
            book.extend(w[i:]+w[:i] for i in range(3))
    assert len(P) == len(set(P)) == 12 and len(H) == len(set(H)) == 20
    assert all(dot(p, p) == (2, 1) for p in P)
    assert all(dot(q, q) == (3, 0) for q in H)
    # Before normalization: phi^2 = 1+phi; sqrt(5)=2phi-1.
    assert all(le(dot(p, q), (1, 1)) for p in P for q in H)
    assert all(le(dot(q, r), (-1, 2)) for q, r in combinations(H, 2))
    triangles = [(p, q, r) for p in P for q, r in combinations(H, 2)
                 if dot(p, q) == dot(p, r) == (1, 1)
                 and dot(q, r) == (-1, 2)]
    assert len(triangles) == 60
    assert all(sum(p == x for x, y, z in triangles) == 5 for p in P)
    assert all(sum(q in (y, z) for x, y, z in triangles) == 6 for q in H)
    # s^2=(1+2/sqrt(5))/3 < .8^2 and t=sqrt(5)/3 > .7.
    assert 4 < 5*(3*Q('0.8')**2-1)**2 and 5 > (3*Q('0.7'))**2
    print("lower: 12 + 20 unit directions, 60 triangular facets, degrees 5 and 6")


def optimum():
    def tan(x):
        return trig(x, 1)/trig(x, 0)

    a, b = tan(PI/5), tan(2*PI/15)
    w = a*a+2*a*b
    c = I('0.92260219454398946', '0.92260219454398948')
    assert c.lo**2*w < 1 < c.hi**2*w
    # Exact u=2 atan(c*tan(pi/5)), v=pi-2u, certified by interval evaluation.
    u = 2*g(2*PI/5, 1/c)
    v = PI-2*u
    assert 0 < v < u < PI
    x, y = gp(u, c), gp(v, c)
    lam = 2*(y-x)/(2*y-x)
    beta = Q('0.061')
    assert Q('0.05347') < lam < Q('0.05348')
    assert PI*lam/3 < beta < 2*PI*lam/5
    aim = PI/15-2*PI*lam/3
    M = maxarea(c)
    assert M < aim+2*beta
    assert (1-lam)*M-PI*lam < aim-beta

    # For k=1 use two common tangents. For k=2 the slopes coincide exactly
    # by definition of lam; no interval comparison for that equality.
    a, b = 2-lam, I(2)
    r = I('0.92538')
    s = PI-2*r
    assert 0 < r < s < PI
    bound = 2*a*g(r, c)+b*g(s, c)-PI+PI*abs(a*gp(r, c)-b*gp(s, c))
    assert bound < aim+beta

    # One negative x: assign the smallest weight m to it.
    for k, m, a, b, r, s in [
        (1, 2-lam, 2-lam, I(2), I('1.53053'), I('1.87588')),
        (2, 2-2*lam, 2-lam, 2-lam, I('1.88598'), I('1.88598')),
    ]:
        assert 0 < r < PI and 0 < s < PI
        bound = a*g(r, c)+b*g(s, c)+m/2*(PI-r-s)-PI
        bound += PI*(abs(a*gp(r, c)-m/2)+abs(b*gp(s, c)-m/2))
        assert bound < aim-beta*(k-2)
    print("upper: weighted facet inequalities and degree coefficients PASS")
    print("optimal cosine strictly between 0.92260219454398946 and 0.92260219454398948")
    return c


def run():
    covered()
    optimum()


if __name__ == "__main__":
    run()
