"""Exact Taylor-rank certificate for observing only |q2-q1|^2.

We use scaled time tau=L*t and initial relative velocities L*a,L*b in
physical time. The effective Newton constant in tau is epsilon=G/L^2.
The state variables are x1, y1, y2, the d entries of a and the d entries
of b. All other entries of x and y are zero. Rows use coefficients of
tau^n, i.e. the n-th derivative divided by n!, from n=0 to k-1.

At epsilon=0 the first three rows come from |x|^2, 2*x.a, |a|^2.
All later rows vanish. For the leading determinant coefficient of
epsilon^(k-3), take the later rows from the force on the unperturbed
straight lines. The direct 1-2 force contributes only combinations of
the first three rows. Exact minors and a row-space test check this at
the chosen point. Thus the leading coefficient is C*m3^(k-3).

This is a finite exact computation for the rank proof, not a bound on
inverting noisy observations or a formalization of the whole theorem.
"""
from fractions import Fraction as Q
from math import isqrt
import json
import sympy as sp


def _q(value):
    if type(value) not in (int, Q, str):
        raise ValueError("use rational input")
    return Q(value)


class _Dual:
    """Value and gradient at one rational point."""
    def __init__(self, value, gradient):
        self.v, self.g = Q(value), tuple(gradient)

    def __add__(self, b):
        if isinstance(b, _Dual):
            return _Dual(self.v+b.v, (x+y for x, y in zip(self.g, b.g)))
        return _Dual(self.v+b, self.g)

    __radd__ = __add__

    def __mul__(self, b):
        if isinstance(b, _Dual):
            return _Dual(self.v*b.v, (b.v*x+self.v*y for x, y in zip(self.g, b.g)))
        return _Dual(self.v*b, (x*b for x in self.g))

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __truediv__(self, b):
        if isinstance(b, _Dual):
            return self * _Dual(1/b.v, (-x/b.v**2 for x in b.g))
        return self * (Q(1)/b)


def _plus(u, v):
    return [x+y for x, y in zip(u, v)]


def _minus(u, v):
    return [x-y for x, y in zip(u, v)]


def _times(c, u):
    return [c*x for x in u]


def _dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def _initial(dim):
    if dim not in (2, 3):
        raise ValueError("dim must be 2 or 3")
    k = 3 + 2*dim
    def variable(value, j):
        return _Dual(value, [int(i == j) for i in range(k)])
    zero = variable(0, -1)
    x = [variable(3, 0)] + [zero]*(dim-1)
    y = [variable(0, 1), variable(4, 2)] + [zero]*(dim-2)
    a = [variable(c, 3+i) for i, c in enumerate((1, 1, 2)[:dim])]
    b = [variable(c, 3+dim+i) for i, c in enumerate((2, -1, 3)[:dim])]
    return x, y, a, b


def _force(z, s, w, n):
    """Next coefficients of S=z.z, W=S^(-3/2), then [tau^n] z*W."""
    s.append(sum(_dot(z[i], z[n-i]) for i in range(n+1)))
    if n == 0:
        r = isqrt(int(s[0].v))
        if r == 0 or r*r != s[0].v:
            raise ArithmeticError("base distances must be positive rational integers")
        w.append(_Dual(Q(1, r**3), (-Q(3, 2*r**5)*x for x in s[0].g)))
    else:
        # 2*S*W' + 3*S'*W = 0, solved at degree n-1.
        w.append(-sum((2*n+i)*s[i]*w[n-i] for i in range(1, n+1))/(2*n*s[0]))
    return [sum(w[i]*z[n-i][j] for i in range(n+1)) for j in range(len(z[0]))]


def jacobian(dim, masses, epsilon=1, *, first_order=False):
    """Return the exact Taylor Jacobian, or its leading row coefficients.

    In first_order mode the final k-3 rows use the unperturbed force.
    Zero masses are allowed here solely to isolate the direct and tidal terms.
    """
    m1, m2, m3 = map(_q, masses)
    eps = _q(epsilon)
    if first_order and eps != 1:
        raise ValueError("first_order mode uses the coefficient, not an epsilon value")
    x, y, a, b = _initial(dim)
    k = 3 + 2*dim
    z = [[x, a], [y, b], [_minus(y, x), _minus(b, a)]]
    sq, inv = [[], [], []], [[], [], []]
    perturbation = []
    for n in range(k-2):
        f, h, j = [_force(z[i], sq[i], inv[i], n) for i in range(3)]
        c = eps / ((n+1)*(n+2))
        u = _times(c, _plus(_times(-(m1+m2), f), _times(m3, _minus(j, h))))
        v = _times(c, _plus(_times(-(m1+m3), h), _times(-m2, _plus(j, f))))
        if first_order:
            perturbation.append(u)
            u = v = _times(0, x)
        for series, nxt in zip(z, (u, v, _minus(v, u))):
            series.append(nxt)
    if first_order:
        rows = [_dot(x, x), 2*_dot(x, a), _dot(a, a)]
        for n in range(3, k):
            rows.append(2*(_dot(x, perturbation[n-2])+_dot(a, perturbation[n-3])))
    else:
        X = z[0]
        rows = [sum(_dot(X[i], X[n-i]) for i in range(n+1)) for n in range(k)]
    return sp.Matrix([s.g for s in rows])


def certificate(dim):
    """Two finite tests plus the all-positive-masses leading coefficient."""
    k = 3+2*dim
    direct = jacobian(dim, (1, 0, 0), first_order=True)
    tidal = jacobian(dim, (0, 0, 1), first_order=True)
    C = tidal.det()
    if not (direct[:3, :] == tidal[:3, :] and direct.rank() == 3 and C != 0):
        raise ArithmeticError("leading certificate failed")
    samples = {}
    for masses in ((1, 1, 1), (2, 3, 5)):
        det = jacobian(dim, masses).det()
        if not det:
            raise ArithmeticError("sample determinant vanished")
        samples[",".join(map(str, masses))] = str(det)
    return dict(dim=dim, outputs=k, columns=["x1", "y1", "y2"]+
                [c+str(i+1) for c in ("a", "b") for i in range(dim)],
                point=[int(t.v) for t in sum(_initial(dim), []) if any(t.g)],
                epsilon_1_determinants=samples, leading_constant=str(C),
                power_epsilon_and_m3=k-3, direct_row_rank=direct.rank())


if __name__ == "__main__":
    print(json.dumps([certificate(d) for d in (2, 3)], indent=2))
