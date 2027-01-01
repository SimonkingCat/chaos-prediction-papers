"""Finite rational tests of central maxima and the plateau inequality."""
from fractions import Fraction as Q
from math import comb

def verify(N,p,rho):
    x=[Q(2*i-N,N) for i in range(N+1)]
    F=lambda z:rho*z*(1-abs(z)**p/(p+1))
    def row(z):
        a=(1+F(z))/2
        return [comb(N,i)*a**i*(1-a)**(N-i) for i in range(N+1)]
    P=list(map(row,x))
    def dot(a,b):
        return sum(t*u for t,u in zip(a,b))
    for z,R in zip(x,P):
        assert min(R)>0 and sum(R)==1
        u=F(z)
        assert dot(R,x)==u
        assert dot(R,[y**3 for y in x])==u**3+(Q(3,N)-Q(2,N*N))*u*(1-u*u)
        if z>0:
            for r in [Q(1,3),Q(1,2),Q(2,3),Q(1)]:
                def test(t):
                    if t<0:
                        return -test(-t)
                    v=min(t,r)
                    return 3*v*r*r-v**3
                assert dot(R,[test(y) for y in x])>=(1-Q(3,2)/(N*r*r))*test(u)
    q=[int(y>0) for y in x]
    snapshots=[]
    for t in range(1,10):
        q=[dot(R,q) for R in P]
        assert all(q[i]+q[N-i]==1 for i in range(N+1))
        snapshots.append(q)
    for r in range(N+1):
        d=N-r
        j=r//2
        for s in range(len(snapshots)):
            actual=max(v[a+d]-v[a] for a in range(r+1) for v in snapshots[s:])
            assert actual==snapshots[s][j+d]-snapshots[s][j]

if __name__=="__main__":
    for p in (2,4,6):
        for N in (3,5,9,13):
            for rho in [Q(4,5),Q(1),Q(11,10)]:
                verify(N,p,rho)
        # A single coefficient of one and N=3^(p+2) give s=1/3.
        N=3**(p+2)
        s=Q(1,3)
        assert N*s**(p+2)==1 and N*s*s==3**p
        print("p =",p,"time exponent",Q(p,p+2),"one-missing exponent",Q(p+1,p+2))
    print("36 finite models passed for horizons 1 to 9.")
