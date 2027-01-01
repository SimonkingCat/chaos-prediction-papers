"""Exact algebra checks for the prediction paper. Python 3.10+, standard library.

Sparse multivariate polynomials over Q[sqrt(3)] generated here from scratch.
Cartesian Taylor calculations do not call the reduced evolution equations.
"""
from fractions import Fraction as F
from math import factorial


class Poly:
    # A monomial is a sorted tuple of variable names. '!' denotes sqrt(3).
    def __init__(self, data):
        if isinstance(data, dict):
            self.terms = {m: v for m, v in data.items() if v}
        elif isinstance(data, str):
            self.terms = {(data,): F(1)}
        else:
            self.terms = {(): F(data)} if data else {}

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in poly(other).terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -v for m, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for k, v in self.terms.items():
            for m, w in poly(other).terms.items():
                mon = tuple(sorted(k + m))
                c = v*w
                if mon[:2] == ('!', '!'):
                    mon, c = mon[2:], 3*c
                out[mon] = out.get(mon, 0) + c
        return Poly(out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * F(1, other)

    def __eq__(self, other):
        return self.terms == poly(other).terms


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


root, u, G, m1, m2, m3 = map(Poly, '!uG123')
mass = m1, m2, m3
edges = ((0, 1), (0, 2), (1, 2))


def cartesian(j, sign, exchange=False):
    """Taylor coefficients of squared distances to degree j, j=1,...,5."""
    a = sign*u
    xy = [(0, 0), (1, 0), (0, F(4, 3)) if j < 4 else (F(1, 2), root/2)]
    lengths = (1, F(4, 3), F(5, 3)) if j < 4 else (1, 1, 1)

    def speed(x, y):
        if j == 1:
            return (a-1)*x, (a-1)*y, 0
        if j == 2:
            return -x-(1+a)*y, -y+(1+a)*x, 0
        if j == 3:
            return -x-a*y, -y+a*x, 0
        if j == 4:
            return -2*x-y-a*y, -x-2*y+a*x, (1+a)*x+(1-a)*y
        assert j == 5
        return -x-a*y, -y+a*x, x-y*root/9

    weights = mass
    r = [[tuple(map(poly, (*p, 0))) for p in xy],
         [tuple(map(poly, speed(*p))) for p in xy]]
    if exchange:
        assert j == 5
        w0, z = Poly('w'), Poly('v')
        weights = m1, m2, m2
        r[1] = [(-x-w0*y, -y+w0*x, z if i else poly(0))
                for i,(x,y) in enumerate(xy)]
    s = [[] for _ in edges]
    w = [[] for _ in edges]
    for n in range(j+1):
        acc = [[0]*3 for _ in mass]
        for e, (i, k) in enumerate(edges):
            d = [[r[t][k][c]-r[t][i][c] for c in range(3)] for t in range(n+1)]
            s[e].append(sum(d[t][c]*d[n-t][c] for t in range(n+1) for c in range(3)))
            assert s[e][0] == lengths[e]**2
            if n+2 > j:
                continue
            # w = s^(-3/2), with 2 s w' = -3 s' w.
            if n == 0:
                w[e].append(poly(F(1, lengths[e]**3)))
            else:
                z = sum((2*n+t)*s[e][t]*w[e][n-t] for t in range(1, n+1))
                w[e].append(-z/(2*n*lengths[e]**2))
            for c in range(3):
                field = G*sum(w[e][t]*d[n-t][c] for t in range(n+1))
                acc[i][c] += weights[k]*field
                acc[k][c] -= weights[i]*field
        if n+2 <= j:
            r.append([[v/((n+1)*(n+2)) for v in row] for row in acc])
    return s


def witnesses():
    # Distance difference coefficient, normalized by u.
    targets = (2, 2, 2, -183*G*m3/1000, 3*G*m2/8, -root*G*m2/36)
    assert (1+u)-(1-u) == targets[0]*u
    for j in range(1, 6):
        s, t = cartesian(j, 1), cartesian(j, -1)
        assert all(x[:j] == y[:j] for x, y in zip(s, t))
        e = 0 if j < 4 else 1
        assert s[e][0] == 1
        assert s[e][j]-t[e][j] == 2*u*targets[j]
        if j == 4:
            assert [x[1] for x in s] == [-4, -4-root, -4+root]
        if j == 5:
            assert [x[1] for x in s] == [-2]*3
            q = 1+u*u-G*sum(mass)
            assert [x[2] for x in s] == [q+1, q+F(1, 9), q+F(4, 9)]
            assert factorial(5)*(s[1][5]-t[1][5]) == -20*root*G*m2*u/3
    print("PASS Cartesian series in Q[sqrt(3),u,G,m1,m2,m3], distances split at orders 0..5")


def exchange_witness():
    # Equal masses m2=m3 and z=(v,v) at the equilateral configuration.
    x, y, z = cartesian(5, 1, exchange=True)
    w, v = Poly('w'), Poly('v')
    beta = root*w/2
    assert x[:5] == y[:5]
    assert x[2]-z[2] == v*v
    assert factorial(5)*(x[5]-y[5]) == 24*G*m2*beta*v*v
    print("PASS spatial exchange witness: f^(5)(0)=24 G m2 beta v^2, lower jets zero")


def transpose(M):
    return [list(col) for col in zip(*M)]


def mul(*Ms):
    out = Ms[0]
    for M in Ms[1:]:
        out = [[sum(a*b for a, b in zip(x, y)) for y in transpose(M)] for x in out]
    return out


def add(U, V, k=1):
    return [[x+k*y for x, y in zip(u, v)] for u, v in zip(U, V)]


def scale(A, k):
    return [[v*k for v in row] for row in A]


def planar():
    """Clear det(S) in the Schur identity, then check all four entries."""
    a, b, c, p, q, r, beta = map(Poly, 'abcpqrz')
    S = [[a,b],[b,c]]
    adj = [[c,-b],[-b,a]]
    det = a*c-b*b
    Q = [[p,q],[q,r]]
    J = [[0,-1],[1,0]]
    B = add(Q, J, beta)
    D = add(mul(transpose(B),adj,B), mul(Q,adj,Q), -1)
    R = mul(D,J,S)
    # -sym(D J S) = beta * [2 det(S) Q - tr(adj(S) Q) S]
    left = scale(add(R, transpose(R)), F(-1,2))
    right = scale(add(scale(Q,2*det), S, -(c*p-2*b*q+a*r)), beta)
    assert left == right
    # Three-date transversality at X=diag(1,4/3).
    # Trace-free Q=[[p,q],[q,-16p/9]], last variable shifts both betas.
    T = [[p,q],[q,-16*p/9]]
    Z = [[1,0],[0,F(9,16)]]
    def square(sign):
        B = add(T, J, r+sign*beta)
        return mul(transpose(B), Z, B)
    delta = add(square(1), square(-1), -1)
    assert delta == scale([[9*(q+r)/8,-2*p],[-2*p,2*(r-q)]],2*beta)
    print("PASS planar Schur identity and full-rank three-date linearization")


def branch():
    # X=diag(1,4/3) with velocities +/- JX, padded in space.
    members = []
    for s in [-1,1]:
        Y = [[1,0,0,-s*F(4,3)],[0,F(4,3),s,0],[0,0,0,0]]
        K = mul(transpose(Y), Y)
        members.append((K[0][0],K[0][1],K[1][1],K[0][2],K[0][3]+K[1][2],
                        K[1][3],K[2][2],K[2][3],K[3][3]))
        n = [[0],[-3*s],[4],[0]]
        assert mul(Y,n) == [[0],[0],[0]]
        assert (n[1][0]*n[2][0] > n[0][0]*n[3][0]) == (s < 0)
    assert members[0] == members[1]
    print("PASS identical S,P,C and distinct kernel signs on the cubic pair")


def interpolation(degree):
    # Interpolate basis vectors with Lagrange products at 0,-1/r,...,-1.
    nodes = [F(-j, degree) for j in range(degree+1)]
    rows = []
    for i, t in enumerate(nodes):
        p = [F(1)]
        for j, z in enumerate(nodes):
            if i == j:
                continue
            p = [(a-z*b)/(t-z) for a,b in zip([0]+p,p+[0])]
        rows.append(p)
    V = [[t**k for k in range(degree+1)] for t in nodes]
    assert mul(V,transpose(rows)) == [[int(i==j) for j in range(degree+1)]
                                     for i in range(degree+1)]
    return tuple(sum(map(abs,row)) for row in transpose(rows))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    witnesses()
    exchange_witness()
    planar()
    branch()
    for d in [3,5]:
        print("PASS inverse Vandermonde row sums",d,*map(str,interpolation(d)))
