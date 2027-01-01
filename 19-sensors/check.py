"""Exact local rank certificates for the squared length of edge 12.

Use time tau = lambda*t, physical velocities lambda*(V,W) and mu = G/lambda².
The nine chart coordinates are a,b,c,z[0:3],w[0:3] where X=(a,0,0), V=(b,c,0).
Rows are Taylor coefficients in tau of |x|² at orders 0 through 8.

At mu=0 the first three rows come from a², 2ab, b²+c² and their first
three columns have determinant 8 at (1,-1,1). All higher rows and the
last six columns vanish there. At first order in mu, the direct 12 force
is independent of z,w. The other force term, divided by m3, is
F(Z-X) - F(Z), F(U)=U/|U|³, along the free lines. Double integration
and contraction with 2(X+tau*V) give the perturbation of |x|².

Thus the full determinant starts with 8 * det(sensitivity) * (mu*m3)^6.
For fixed positive G and masses, each finite Taylor coefficient is polynomial
in mu by the ODE recurrence. Nonzero leading term implies only finitely
many exceptional lambda > 0, including within the admissible interval [1,2].
Transforming back to physical units multiplies the determinant by lambda^31
(sum of row orders minus five velocity columns). This proves existence of
an interior full-rank point, without requiring lambda=1 itself to work.
"""
from itertools import product
from fractions import Fraction as Q
from math import isqrt


X = (1, 0, 0)
V = (-1, 1, 0)
W = (0, 0, 1)
CASES = {"collinear": (Q(5, 2), 0, 0), "noncollinear": (0, Q(4, 3), 0)}


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def force_jacobian(u, v):
    """Coefficients 0..6 of D(U/|U|³) on the line U = u + v*s."""
    q = (Q(dot(u, u)), Q(2*dot(u, v)), Q(dot(v, v)))
    d = Q(isqrt(q[0].numerator), isqrt(q[0].denominator))
    if not d or d*d != q[0]:
        raise ValueError("initial radius must be positive rational")
    # b = q^(-5/2) satisfies 2 q b' + 5 q' b = 0.
    b = [d**-5]
    for n in range(1, 7):
        rhs = (2*n + 3)*q[1]*b[n-1]
        if n >= 2:
            rhs += (2*n + 6)*q[2]*b[n-2]
        b.append(-rhs / (2*n*q[0]))

    def entry(i, j, n):
        pair = u[i]*u[j], u[i]*v[j]+v[i]*u[j], v[i]*v[j]
        return sum(((i == j)*q[k] - 3*pair[k])*b[n-k] for k in range(min(n, 2)+1))

    return [[[entry(i, j, n) for j in range(3)] for i in range(3)] for n in range(7)]


def sensitivity(z, w=W):
    """Rows 3..8, columns z then w, with the factor mu*m3 stripped."""
    p = force_jacobian(sub(z, X), sub(w, V))
    q = force_jacobian(z, w)

    def contribution(u, n, j, shift):
        # A w perturbation inserts a factor s inside the integral.
        # Twice integrating s^(n-2) gives tau^n / (n*(n-1)).
        order = n-2-shift
        if order < 0:
            return Q(0)
        col = [p[order][i][j]-q[order][i][j] for i in range(3)]
        return 2*dot(u, col)/(n*(n-1))

    return [[contribution(X, n, j, s) + contribution(V, n-1, j, s)
             for s in (0, 1) for j in range(3)] for n in range(3, 9)]


def determinant(rows):
    a = [list(map(Q, row)) for row in rows]
    d = Q(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d *= a[i][i]
        for j in range(i + 1, len(a)):
            scale = a[j][i] / a[i][i]
            a[j] = [b-scale*c for b, c in zip(a[j], a[i], strict=True)]
    return d


def mod101(r):
    return r.numerator * pow(r.denominator, -1, 101) % 101


def certificate(name):
    z = CASES[name]
    distances_sq = [dot(u, u) for u in (X, z, sub(z, X))]
    speeds_sq = [dot(u, u) for u in (V, W, sub(W, V))]
    gram_det = dot(X, X)*dot(z, z) - dot(X, z)**2
    if not (Q(1, 4) < distances_sq[0] < min(distances_sq[1:])
            and max(distances_sq) < 9 and dot(X, V) < 0
            and 4*max(speeds_sq) < 100):
        raise ArithmeticError("interior, closest-edge or approach condition failed")
    if not (gram_det == 0 if name == "collinear" else gram_det > Q(1, 2)):
        raise ArithmeticError("unexpected position rank or Gram bound")
    rows = sensitivity(z)
    det = determinant(rows)
    residues = [[mod101(x) for x in row] for row in rows]
    if mod101(det) != {"collinear": 9, "noncollinear": 77}[name] or (
            mod101(determinant(residues)) != mod101(det)):
        raise ArithmeticError("rank certificate failed")
    return dict(z=z, w=W, distances_sq=distances_sq, speeds_sq_at_unit_scale=speeds_sq,
                gram_det=gram_det, rows=rows, det=det, det_mod101=mod101(det),
                rows_mod101=residues, full_leading=8*det)



def design(area, h, T, eps):
    """Named channels, required scalar counts, simultaneous dates and scales."""
    assert 0 < h <= T <= 1 and 0 < eps <= 1
    d = 2 if area else 3
    b = [T**j*min(1,eps/h**j) for j in range(6)]
    menu = [("none",0,6,max(b)),
            ("beta",1,3,max(eps,b[1],b[2])),
            ("beta,D",1+d,2,max(eps,b[1])),
            ("C",3,2,max(eps,b[1],T**3)),
            ("P",3,1,max(eps,T**2)),
            ("P,C",6,1,max(eps,T**3)),
            ("beta,D,P",4+d,1,eps)]
    v = sorted([b[1]]*3+[b[2]]*3+([] if area else [b[3]]),reverse=True)
    powers = (5,2,2,1,1,1,0,0) if area else (5,2,2,2,1,1,1,0)
    answers = []
    for q in range(8):
        entry = min((a for a in menu if a[1]<=q), key=lambda a:(a[3],a[1]))
        target = max(b) if q==0 else max(eps,v[q] if q<len(v) else 0)
        assert entry[3] == target
        if eps <= h**5:
            assert target == eps*(T/h)**powers[q]
        answers.append(entry)
    return answers


def gram(U, V):
    return [dot(a, b) for a in zip(*U) for b in zip(*V)]


def antipodes(delta, r, scale, v):
    """Prescribe dP, dC, dBeta and realize exact Cartesian endpoint differences."""
    a,b,c,d,e,f,g = delta
    B = (a/2,b/2-g,b/2+g,c/2)
    p = (B[0]/2,B[1]/2)
    u = tuple((B[2+i]/2-r*p[i])/scale for i in range(2))
    C = (d,e,e,f)
    H = [[(C[2*i+j]/2-v[i]*p[j]-p[i]*v[j])/(2*scale)
          for j in range(2)] for i in range(2)]
    def state(t):
        U = [(1,r),(0,t*u[0]),(0,t*u[1])]
        V = [tuple(v[i]+t*p[i] for i in range(2))]
        V.extend(tuple((i==j)*scale+t*H[i][j] for j in range(2)) for i in range(2))
        return gram(U,U), gram(U,V), gram(V,V)
    plus, minus = state(1),state(-1)
    assert tuple(sub(x,y) for x,y in zip(plus,minus)) == ((0,0,0,0),B,C)


def spatial_checks():
    for signs in product((-1,0,1), repeat=7):
        values = tuple(Q(x,100) for x in signs)
        antipodes(values, Q(2), Q(1), (0,0))
        antipodes(values, Q(5,2), Q(3,2), (Q(-3,2),0))
    for a,b in product(range(-5,6),repeat=2):
        x,y,z = a*a,a*b,b*b
        assert (x+z)**2 == (x-z)**2+4*y*y
    for l in (Q(1), Q(3,2), Q(7,4)):
        # Gram differential at V1=(-l,l,0), V2=(0,0,l) with P fixed.
        V0 = [(-l,0),(l,0),(0,l)]
        directions = [[(0,-1),(Q(3,4),0),(0,0)],
                      [(0,0),(0,0),(1,0)],[(0,0),(0,0),(0,1)]]
        def col(H):
            a,b,c,d = gram(V0,H)
            return (2*a,b+c,2*d)
        matrix = list(zip(*(col(H) for H in directions)))
        assert matrix == [(3*l/2,0,0),(l,l,0),(0,0,2*l)]
        assert determinant(matrix) == 3*l**3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    spatial_checks()
    print("Paired Cartesian perturbations, rank-one trace and regular chart checked")
    for name in CASES:
        print("Nearest-edge sensitivity minor", name, "mod 101", certificate(name)["det_mod101"])
    count = 0
    for area in (False, True):
        for k in range(1,11):
            for j in range(k+1):
                for n in range(6*k+2):
                    design(area,Q(1,2**k),Q(1,2**j),Q(1,2**n))
                    count += 1
    print("Exact sensor menus across", count, "regimes and eight budgets")
    for eps in (Q(1,10**12), Q(3,10000), Q(3,1000)):
        print("Three-channel example",eps,design(False,Q(1,100),Q(1,10),eps)[3])
