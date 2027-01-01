"""Exact symbolic examples for Observation Windows. Python 3, SymPy."""
import sympy as s

def ranks(x,F,g):
    now=list(g)
    rows=[]
    out=[]
    for _ in range(len(x)):
        rows.extend(now)
        out.append(s.Matrix(rows).jacobian(x).rank())
        now=[v.xreplace(dict(zip(x,F))) for v in now]
    return out

for n in range(2,8):
    x=s.symbols('x:'+str(n))
    assert ranks(x,(*x[1:],x[0]**2),[x[0]])==list(range(1,n+1))
    for r in range(2,n):
        F=(s.Integer(0),*x[2:],x[1])
        g=[x[1],x[0]]+[x[0]*x[i] for i in range(2,r)]
        rr=ranks(x,F,g)
        assert rr==[max(r,j+2) for j in range(n-1)]+[n]
        if (n,r)==(4,3): print('Singular prefix ranks',rr[:3])
    q=x[0]
    V=s.Matrix([*x[1:],0])
    for i in range(n):
        assert q==x[i]
        q=(s.Matrix([q]).jacobian(x)*V)[0]
    assert q==0

a,b,c=s.symbols('a b c')
F={a:0,b:c,c:c}
h=s.Matrix([a,a*b])
g=s.Matrix([a**2,a**2*b+a**3,a*b])
assert g.jacobian([a,b,c]).rank()==2 and g.jacobian([a,b,c])[:,2].is_zero_matrix
assert h.xreplace(F).is_zero_matrix and b.xreplace(F)==c
assert g==s.Matrix([h[0]**2,h[0]*h[1]+h[0]**3,h[1]])
print('Rank windows, Lie chain and polynomial state checks passed')

x,y=s.symbols('x y')
D=[s.expand(((x+2**j-1)**3-(y+2**j-1)**3)/8**j) for j in range(4)]
assert s.expand(D[3]-D[0]/64+7*D[1]/32-7*D[2]/8)==0
for j,target in enumerate([0,0,18*(x-y)/64]):
    assert s.rem((D[j]-target).subs(y,-1-x),x*x+x+1,x)==0
G=s.groebner([x**3-y**3,x**4-y**4],x,y,domain=s.QQ)
for j in (3,4):
    delta=s.expand(((x+x*x)/2)**j-((y+y*y)/2)**j)
    assert G.reduce(delta)[1]==0
    if j==3: assert delta.coeff(x,5)==s.Rational(3,8)
assert 5 not in {3*i+4*j for i in range(6) for j in range(6)}
print('Cubic obstruction and cusp ideal certificates verified')
