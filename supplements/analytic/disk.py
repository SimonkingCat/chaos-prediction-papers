"""Exact rational disk coefficients, with a tidal input alternative. See README.md."""
from fractions import Fraction as Q
from series import (vector, gram, dot, minus, scale, relative, root, polar, assemble,
                    gram_from_jet, position)
from math import comb

def field(basis,mu):
    """Independent differentiation of projected multipoles on the frozen axis."""
    x,y,a,b=basis
    s,c=dot(x,x),dot(x,y)
    d2=d3=0
    for z,v,m in ((x,a,mu[1]),(y,b,mu[2])):
        k,h,l,d=dot(x,z),dot(x,v),dot(z,v),root(dot(z,z))
        d2+=m*(6*k*h/d**5-15*k*k*l/d**7+3*s*l/d**5)
        d3+=m*(45*k*k*h/d**7-105*k**3*l/d**9-9*s*h/d**5+45*s*k*l/d**7)
    return 15*c/(2*dot(y,y))*d2-d3

def tidal_gram(s,mu,reading):
    """s_e[0:3] and a calibrated L'(0); require physically compatible data."""
    S=polar(s,0)
    sigma,c,r2=S
    r=root(r2)
    P2=scale(polar(s,1),Q(1,2))
    u,mid,w=P2
    ref=relative(assemble(S,P2,(0,0,0),0),mu,2)[0]
    C=minus(polar(s,2),polar(ref,2))
    gain=9*mu[2]*sigma/r**5
    rem=(mu[1]*u*(24-45*c/r2)/root(sigma)**3
         -15*mu[2]*c*w*(3*sigma+c*c/r2)/(2*r**7))
    return assemble(S,P2,C,mid-(reading-rem)/gain)

def prod(x,y,n):
    return [sum(x[k]*y[i-k] for k in range(i+1)) for i in range(n+1)]

def power(x,b,n):
    """Normalized branch (x(t)/x(0))**b, for rational b."""
    y=[Q(1)]
    for i in range(1,n+1):
        y.append(sum(((b+1)*k-i)*x[k]*y[i-k] for k in range(1,i+1))/(i*x[0]))
    return y

def compose(x,y,n):
    assert y[0]==0
    o=[Q(0)]*(n+1)
    for b in reversed(x[:n+1]):
        o=prod(o,y,n)
        o[0]+=b
    return o

def disk(K,mu,N,a):
    """t(w), three d_e(w); O(N^4) rational operations, not intended for long spans."""
    if N<2 or not isinstance(a,Q) or a<=0:raise ValueError('order >=2 and positive Fraction required')
    s,d,x,y=relative(K,mu,N)
    U=[Q(0)]*N
    B=U.copy()
    for j,z in enumerate((x,y,[minus(q,p) for p,q in zip(x,y)])):
        v=[scale(z[i+1],i+1) for i in range(N)]
        Kv=[tuple(dot(row,c) for row in K) for c in v]
        inv=power(s[j],Q(-1,2),N-1)
        inv2=power(s[j],Q(-1),N-1)
        for i in range(N):
            U[i]+=sum(dot(v[k],Kv[i-k]) for k in range(i+1))+sum(mu)*inv[i]/d[j][0]
            B[i]+=inv2[i]/s[j][0]
    D=prod(U,B,N-1)
    if a*a*D[0]>Q(1,1024**2):
        raise ValueError('a too large for the strip certificate')
    H=power(D,Q(-1,2),N-1)
    t=[Q(0)]
    for i in range(N):
        h=compose(H,t,i)
        t.append(a*sum(h[i::-2])/(i+1))
    # Independent check using the forward clock integral, not the inverse ODE.
    h=power(D,Q(1,2),N-1)
    forward=compose([Q(0)]+[r/(i+1) for i,r in enumerate(h)],t,N)
    assert forward==[a/i if i%2 else Q(0) for i in range(N+1)]
    return t,[compose(row,t,N) for row in d]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    mu=(1,2,3)
    for basis in ((vector(Q(3,4),0,0),vector(0,1,0),vector(Q(-1,4),Q(1,5),Q(1,7)),vector(Q(1,3),0,Q(-1,6))),
                  (vector(1,0,0),vector(2,0,0),vector(0,1,0),vector(0,0,2))):
        K=gram(basis)
        s=relative(K,mu,5)[0]
        recovered=tidal_gram([r[:3] for r in s],mu,field(basis,mu))
        assert K==recovered==gram_from_jet(s,mu,3)[0]
        print("PASS recovered Gram, L'(0) =",field(basis,mu))
        t,d=disk(recovered,mu,14,Q(1,16384))
        assert all(d[j][0]==root(s[j][0]) and d[j][1]==s[j][1]*t[1]/(2*d[j][0]) for j in range(3))
        print('PASS inverse clock order 14; first distance coefficients',d[0][:3])
    # Exact rotating Lagrange solution with unit lengths at angular speed sqrt(6).
    K=assemble(vector(1,Q(1,2),1),vector(0,0,0),vector(6,3,6),0)
    # beta=0 here is a formal representative; only distances are used.
    a=Q(1,16384)
    t,d=disk(K,mu,14,a)
    assert all(row==[1]+[0]*14 for row in d)
    assert t==[a/i if i%2 else 0 for i in range(15)]
    print('PASS rigid equilateral distance and clock solution through order 14')
