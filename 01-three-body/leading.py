"""Independent closed binomial series for the small-gravity leading Jacobian.
No dual numbers, trajectory recurrence, or import of one_distance.
First variation by direct binomial differentiation.
"""
from math import comb
import sympy as sp


def rows(d):
    assert d in (2,3)
    k = 2*d+3
    u = sp.symbols("u0:"+str(k))
    x = sp.Matrix([u[0]]+[0]*(d-1))
    y = sp.Matrix([u[1],u[2]]+[0]*(d-2))
    a = sp.Matrix(u[3:3+d])
    b = sp.Matrix(u[3+d:])
    eval_at = dict(zip(u,[3,0,4]+[1,1,2][:d]+[2,-1,3][:d]))
    # [t^j] |z+t w|^{-3}, obtained by expanding (A+B t+C t^2)^(-3/2).
    def force(z,w):
        A,B,C = z.dot(z),2*z.dot(w),w.dot(w)
        def weight(j):
            return sum(sp.binomial(-sp.Rational(3,2),l)*comb(l,j-l)
                       *B**(2*l-j)*C**(j-l)*A**(-sp.Rational(3,2)-l)
                       for l in range((j+1)//2,j+1))
        return [z*weight(j)+w*weight(j-1) for j in range(k-2)]
    def gradient(f):
        return [sp.diff(f,s).subs(eval_at,simultaneous=False) for s in u]
    def build(forces):
        res = [gradient(f) for f in (x.dot(x),2*x.dot(a),a.dot(a))]
        for j in range(3,k):
            expr = 2*x.dot(forces[j-2])/(j*(j-1))+2*a.dot(forces[j-3])/((j-1)*(j-2))
            res.append(gradient(expr))
        return sp.Matrix(res)
    return build([-v for v in force(x,a)]),build([z-w for z,w in zip(force(y-x,b-a),force(y,b))])


