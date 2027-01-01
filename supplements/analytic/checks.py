"""Exact rational checks for Local.md. Run with python3 -B checks.py."""
from fractions import Fraction as F
from series import (gram, root, dot, add, plus, minus, scale, vector, relative,
                    gram_from_jet, position, plane_cross, assemble, minimum_bounds,
                    tail, rate_bound)


def product(a, b, n):
    return sum(a[k]*b[n-k] for k in range(n+1))


def cartesian(basis, mu, N):
    """Independent inertial-coordinate integration with reciprocal d^3 by division."""
    q = [[vector(0,0,0), vector(0,0,0)], [basis[0],basis[2]], [basis[1],basis[3]]]
    pairs = ((0,1),(0,2),(1,2))
    z, s, d, d3, f = ([[] for i in range(3)] for j in range(5))
    for n in range(N+1):
        acc = [vector(0,0,0)]*3
        for e,(i,j) in enumerate(pairs):
            z[e].append(minus(q[j][n],q[i][n]))
            s[e].append(sum(dot(z[e][k], z[e][n-k]) for k in range(n+1)))
            d[e].append(root(s[e][0]) if not n else
                        (s[e][n]-sum(d[e][k]*d[e][n-k] for k in range(1,n)))/(2*d[e][0]))
            d3[e].append(product(d[e],s[e],n))
            f[e].append((F(n==0)-sum(d3[e][k]*f[e][n-k] for k in range(1,n+1)))/d3[e][0])
            impulse = add(scale(z[e][k], f[e][n-k]) for k in range(n+1))
            acc[i] = plus(acc[i], scale(impulse, mu[j]))
            acc[j] = minus(acc[j], scale(impulse, mu[i]))
        if n+2<=N:
            for b in range(3):
                q[b].append(scale(acc[b],F(1,(n+1)*(n+2))))
    return s, d, z, q


def check_lift(basis, mu, N):
    K = gram(basis)
    s,d,x,y = relative(K, mu, N)
    ref_s,ref_d,z,q = cartesian(basis,mu,N)
    assert (s,d)==(ref_s,ref_d)
    for n in range(N+1):
        assert position(x[n],basis)==z[0][n]
        assert position(y[n],basis)==z[1][n]
        cm = scale(add(scale(q[i][n], mu[i]) for i in range(3)), F(1,sum(mu)))
        if n>=2:
            assert cm == (0,0,0)
        offset = scale(add(scale(z[i][n],mu[i+1]) for i in range(2)), F(1,sum(mu)))
        assert minus(cm,offset)==q[0][n]


def check_jet(K, mu, dimension, mode, N=16):
    s,d,_,_ = relative(K, mu, N)
    count = 4 if dimension==2 else 6
    inferred, branch = gram_from_jet([row[:count] for row in s],mu,dimension)
    assert mode==branch
    if mode!="homographic":
        assert K==inferred
    ss,dd,_,_ = relative(inferred, mu,N)
    assert (s,d)==(ss,dd)
    return s


def equilateral(Q, beta, L):
    S = vector(1,F(1,2),1)
    C = plus(plane_cross(S, Q, beta),vector(L[0]**2,L[0]*L[1],L[1]**2))
    return assemble(S,Q,C,beta)


def check_all():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    mu = (1,2,3)
    basis = (vector(F(3,4),0,0),vector(0,1,0),
             vector(F(-1,4),F(1,5),F(1,7)), vector(F(1,3),0,F(-1,6)))
    col = (vector(1,0,0),vector(2,0,0),vector(0,1,0),vector(0,0,2))
    check_lift(basis,mu,24)
    check_lift(col,mu,16)
    print("PASS independent Cartesian recurrences and center-of-mass lift through orders 24 and 16")
    check_jet(gram(basis),mu,3,"split-0")
    check_jet(gram(col),mu,3,"split-0")
    plane = col[:3]+(vector(0,2,0),)
    check_jet(gram(plane),mu,2,"split-0")
    print("PASS generic and collinear jets")
    zero = vector(0,0,0)
    S = vector(F(9,16),0,1)
    ps = [check_jet(assemble(S,zero,plane_cross(S,zero,b),b),mu,2,"split-0")
          for b in (F(1,2),F(-1,2))]
    assert all(u[:3]==v[:3] for u,v in zip(*ps))
    assert any(u[3]!=v[3] for u,v in zip(*ps))
    print("PASS planar unequal sides agree through order 2 and differ at order 3")
    sq = vector(1,F(1,2),1)
    unequal = vector(1,F(-2,3),-1)
    for sign in (-1,1):
        b = sign*F(3,4)
        check_jet(equilateral(unequal,b,(1,2)),mu,3,"split-1")
        check_jet(equilateral(unequal,b,(0,0)),mu,2,"plane-Schur")
        K = equilateral(scale(sq,F(1,3)),b,(0,0))
        for dimension in (2,3):
            check_jet(K,mu,dimension,"homographic")
        circle = equilateral(zero,sign*F(3,2),(0,0))
        s = check_jet(circle,(1,1,1),2,"homographic")
        assert all(row==[1]+[0]*16 for row in s)
    print("PASS equilateral split-1, plane-Schur, homographic, exact rigid rotation")
    sp,sm = [check_jet(equilateral(zero,b,(2,0)),mu,3,"split-2")
             for b in (F(3,4),F(-3,4))]
    assert all(p[:5]==m[:5] for p,m in zip(sp,sm))
    diff = tuple(p[5]-m[5] for p,m in zip(sp,sm))
    assert diff == (F(-9,5),F(0),F(3,5))
    print("PASS split-2 opposite signs agree through order 4 and differ at order 5:",
          ", ".join(map(str,diff)))
    rho, vmax, R, T, N = F(3,4), F(1), F(1,32), F(1,64), 32
    assert all(dot(w,w)<=vmax**2 for w in (*basis[2:], minus(basis[2], basis[3])))
    assert rate_bound(rho,vmax,sum(mu),R)
    assert not rate_bound(rho,vmax,sum(mu),2*R)
    s,d,_,_ = relative(gram(basis),mu,N)
    assert min(row[0] for row in d)==rho
    K,branch = gram_from_jet([r[:6] for r in s],mu,3)
    assert relative(K,mu,N)[1]==d
    lo,hi = minimum_bounds(d,T,rho,R)
    assert tail(rho,T/R,N)==F(1,2**35)
    def interval_text(lo,hi,k=10**12):
        return f"[{(k*lo)//1}/{k}, {-((-k*hi)//1)}/{k}]"
    print("PASS times R =",R,"T =",T,"degree",N,"error <=",tail(rho,T/R,N))
    assert F(745307788583,10**12)<=lo<=hi<=F(745307788642,10**12)
    print("Certified minimum",interval_text(lo,hi))
    threshold = F(373,500)
    a,b = F(0),T
    assert hi<threshold<rho
    for _ in range(26):
        t = (a+b)/2
        u,v = minimum_bounds(d,t,rho,R)
        if u>threshold:
            a=t
        elif v<threshold:
            b=t
        else:
            break
    assert minimum_bounds(d,a,rho,R)[0]>threshold
    assert minimum_bounds(d,b,rho,R)[1]<threshold
    assert (a,b)==(F(14618727,1073741824),F(58474909,4294967296))
    print("PASS threshold",threshold,"first crossing inside",a,b,"width",b-a)
    print("PASS all finite checks. Convergence and general inversion rely on the written proof.")


if __name__=="__main__":
    check_all()
