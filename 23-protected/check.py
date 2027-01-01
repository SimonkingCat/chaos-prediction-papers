"""Self-contained symbolic certificate. Python 3.10+ and SymPy 1.14."""
from itertools import combinations_with_replacement
from sympy import Matrix, Poly, Rational as Q, diff, expand, groebner, prod, symbols

if not __debug__:
    raise RuntimeError("Enable assertions")


def discover(X, parameters, fields, degree, flow=False, unseen=()):
    """Find directions by coefficient constraints, then certify closure by ideal membership.

    The nominal parameter point is zero. The example sensors are coordinate
    projections. Unseen coordinates span the exact sensor kernel.
    """
    X2 = symbols("y:"+str(len(X)))
    dictionary = [prod(term) for d in range(1, degree+1)
                  for term in combinations_with_replacement(X, d)]

    def perturbed(f):
        if flow:
            return expand(sum(diff(f, x)*v for x, v in zip(X, fields)))
        return expand(f.xreplace(dict(zip(X, fields))))

    def nominal(f):
        return expand(perturbed(f).subs(dict.fromkeys(parameters, 0)))

    def delta(f):
        return expand(f-f.xreplace(dict(zip(X, X2))))

    orders = [dictionary]
    labels = []
    for j in range(6):
        current = orders[-1]
        if not current:
            return labels
        rows = []
        for function in [lambda f: perturbed(f)-nominal(f)]+[
                lambda f, x=x: diff(f, x) for x in unseen]:
            vectors = [Poly(function(f), *X, *parameters).as_dict() for f in current]
            for key in sorted(set().union(*vectors)):
                rows.append([v.get(key, 0) for v in vectors])
        kernel = Matrix(rows or [[0]*len(current)]).nullspace()
        orders = [[expand(sum(a*b for a,b in zip(block, v))) for v in kernel]
                  for block in orders]
        labels.append(len(kernel))
        if not kernel:
            return labels
        actual = [delta(f) for block in orders for f in block]
        basis = groebner(actual, *X, *X2, domain="QQ")
        nxt = [nominal(f) for f in orders[-1]]
        if all(basis.reduce(delta(f))[1] == 0 for f in nxt):
            print("Degree", degree, "flow", flow, "basis excluding constants", orders[0],
                  "closed at", j)
            return labels
        orders.append(nxt)
    raise AssertionError("No closure within the example test limit")


X = x0,x1,x2,x3 = symbols("x0:4")
p,w,h,wp,hp,a = symbols("p w h wp hp a")
u, v = x3, (x1+x0**2)/2
q, b = p*x2+w, 2*x2**2-1
F = (q, x3**2-q**2, b+(1-b**2)*h, v)
assert discover(X, (p,w,h), F, 1) == [1,1]
assert discover(X, (p,w,h), F, 2) == [3]
# Only x3 exact. A direction surviving the first round fails at the second.
assert discover(X, (p,w,h), F, 1, unseen=(x0,x1,x2)) == [1,0]
assert expand(v.xreplace(dict(zip(X,F)))-u**2/2) == 0
assert u.xreplace(dict(zip(X,F))) == v
z, t = symbols("z t")
assert expand(v.subs(x1, 2*t-x0**2)-t) == 0
outputs = Matrix([v, x3**2/2, F[0], F[2], F[0].subs(w,wp), F[2].subs(h,hp)])
minor = outputs.jacobian([x1,x3,w,h,wp,hp]).det()
assert expand(minor-x3*(1-b**2)**2/2) == 0
print("Paired successor rank witness", minor.factor())

s = x1+x0**2/4
f0 = -x0+p*x2+w
f1 = -s**3-x0*f0/2
f2 = -x2+(1-x2**2)*h
assert discover(X[:3], (p,w,h), (f0,f1,f2), 1, True) == [0]
assert discover(X[:3], (p,w,h), (f0,f1,f2), 2, True) == [1]
assert discover(X[:3], (p,w,h,a), (f0,f1+a,f2), 2, True) == [0]
assert expand(diff(s,x0)*f0+f1+s**3) == 0
assert expand(s.subs(x1, t-x0**2/4)-t) == 0
assert Matrix([f0,f2]).jacobian([w,h]).det() == 1-x2**2
assert Matrix([f0,f1+a,f2]).jacobian([w,a,h]).det() == 1-x2**2
d = Q(1,16)
lo, hi = (Q(7,8)**2-d)/2, (1+d)/2
assert (hi-lo)/2 == Q(23,256) == 3*d/2-d**2
assert (hi+lo)/2 == Q(113,256)
E0 = d+d*(1-d)/2
assert E0 == Q(47,512)
assert -Q(113,512)-d+Q(7,8)**2/4 == -E0
assert -Q(113,512)+d+Q(1,4) == E0
assert E0**3 < Q(1,512) == Q(1,8)**3
m, E, A, c, k = symbols("m E A c k")
rhs = -(c+3*k*E**2)*m-k*m**3
for sign in (1,-1):
    state = m+sign*E
    gap = sign*(-c*state-k*state**3+sign*A-rhs)
    assert expand(gap-(A-c*E-k*E**3-3*k*E*m**2)) == 0
print("Exact radii", (hi-lo)/2, E0, Q(1,8), "and cubic comparison verified")
