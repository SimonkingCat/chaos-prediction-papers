"""Exact finite symbolic checks. The dimension proofs in paper.tex use topology."""
import sympy as s
a,z=s.symbols('a z')
for r in (2,3,5):
    x=s.symbols('x:'+str(r))
    for p in (3,5,7):
        F=(*x[1:],x[0]+x[1]+z*x[0]**(p+1))
        u=[a*v for v in x]
        P=(*u[1:],u[0]+u[1]+u[0]**(p+1))
        assert all(s.expand(a*v.subs(z,a**p)-w)==0 for v,w in zip(F,P))
        w=s.Matrix([z*v**p for v in x])
        assert w.jacobian(x).det()==p**r*z**r*s.prod(v**(p-1) for v in x)
        Y=s.Matrix([*w,z*F[-1]**p])
        q=Y.diff(z).subs(z,0)
        assert q==s.Matrix([v**p for v in x]+[(x[0]+x[1])**p])
        e=s.eye(r)
        vectors=[*e.columnspace(),e[:,0]+e[:,1]]
        M=s.Matrix.hstack(*(q.subs(dict(zip(x,v))) for v in vectors))
        assert M.det()==2**p-2
        # Radial identity on general vector x with z=a^p
        m=(p-1)//2
        H=s.factor(sum(v**2 for v in u)**m)
        assert s.simplify(H*a-a**p*sum(v**2 for v in x)**m)==0
print('Odd powers 3, 5, 7 in dimensions 2, 3, 5 passed')

x,y,A,B,C=s.symbols('x y A B C')
for p in (2,4,6,8):
    Y=[z*x**p,z*y**p,z*(A*x+B*y+C*z*x**(p+1))**p]
    polys=[s.Poly(v,x,y,z) for v in Y]
    assert polys[-1].coeff_monomial(x**(p-1)*y*z)==p*A**(p-1)*B
    assert all(i+j==p*k for f in polys for i,j,k in f.monoms())
    assert all(any(mon[i]%2 for f in polys for mon in f.monoms()) for i in (0,1))
    assert s.Matrix(Y).jacobian([x,y,z]).rank()==2
    # Even flip ignored by the first two readings
    assert not any(mon[0]%2 for f in polys[:2] for mon in f.monoms())
print('Even powers 2, 4, 6, 8 passed the rank and flip tests')
