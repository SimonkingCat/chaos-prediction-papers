"""Rational transition rows, deletion marginals and waiting times."""
from fractions import Fraction as Q
from math import comb

def check(N,b,B,theta,threshold=None):
    C=Q(1,24)
    A=1-B-C
    F=lambda x:b*x*(3-x*x)/2
    r=Q(1,N)
    L=1-2*r
    g=1/(1-r)
    m=N//2
    w=r if m%2==0 else 3*r
    D=Q(comb(2*m,m),4**m)
    u=g*(b+F(L))/2
    v=A*(L*F(w)-w*F(L))/(L+w)+B*((b-F(L))/2-u*r)
    lam=1-C*(1-theta)
    c=A*(L-w)/(L+w)-B*g*r+C*theta*(-1)**m*D
    delta=g*v/(lam-u)
    if threshold:
        eps,T=threshold
        U=lambda t:(c+delta)*lam**(t-1)+(g*b-delta)*u**(t-1)
        assert U(T-1)>2*eps>=U(T)
        print("Passed crossing",N,b,theta,T)
        return
    X=[Q(2*j-N,N) for j in range(N+1)]
    Z=[(-1)**(j+1) for j in range(N+1)]
    H=[1 if x>0 else -1 for x in X]
    mult=[comb(N,j) for j in range(N+1)]
    deleted=[]
    for x,s in zip(X,Z):
        row=[C*(1+theta*s*z)*k/2**N for z,k in zip(Z,mult)]
        p=(1+g*(F(x)/B-s*r))/2
        row[X.index(s*r+1-r)]+=B*p
        row[X.index(s*r-1+r)]+=B*(1-p)
        row[X.index(s*w)]+=A*L/(L+w)
        row[X.index(-s*L)]+=A*w/(L+w)
        assert min(row)>0 and sum(row)==1
        mean=lambda y:sum(a*d for a,d in zip(row,y))
        assert mean(X)==F(x) and mean(Z)==lam*s
        assert mean(list(map(F,X)))==u*F(x)+v*s
        assert mean(H)==g*F(x)+c*s
        a=[p/k for p,k in zip(row,mult)]
        deleted.append([l+r for l,r in zip(a,a[1:])])
    return deleted

if __name__=="__main__":
    for b,B,eps,steps in [(Q(2,3),Q(7,10),Q(1,10),(10,3002)),
                           (Q(4,5),Q(5,6),Q(1,20),(16,2070))]:
        for n in [51,53]:
            assert check(n,b,B,0)==check(n,b,B,1-Q(1,n))
            print("Passed all count rows",n,b)
        for theta,T in zip([0,Q(512,513)],steps):
            check(513,b,B,theta,(eps,T))
