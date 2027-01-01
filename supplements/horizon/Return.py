"""R93. Exact Newton Taylor coefficients from a marked return determinant.
A second, nonlinear recurrence propagates directional derivatives directly.
All coordinates and Taylor coefficients here are rational at the box center.
"""
from fractions import Fraction as Q
from typing import NamedTuple


class Dual(NamedTuple):
    x: Q
    d: Q

    def __add__(self,b):
        if not isinstance(b,Dual):
            b=Dual(Q(b),Q(0))
        return Dual(self.x+b.x,self.d+b.d)

    __radd__=__add__

    def __neg__(self):
        return Dual(-self.x,-self.d)

    def __sub__(self,b):
        return self+(-b)

    def __mul__(self,b):
        if not isinstance(b,Dual):
            b=Dual(Q(b),Q(0))
        return Dual(self.x*b.x,self.x*b.d+self.d*b.x)

    __rmul__=__mul__

    def __truediv__(self,b):
        if not isinstance(b,Dual):
            b=Dual(Q(b),Q(0))
        return Dual(self.x/b.x,(self.d*b.x-self.x*b.d)/(b.x*b.x))


# q=(q2-q1,q3-q1), edges x,y,y-x. A_e gives the two acceleration weights.
A=((-3,-2),(-3,-4),(3,-2))
E=((1,0),(0,1),(-1,1))
D0=(Q(3,4),Q(1),Q(5,4))


def jet(N,col):
    q=[[Dual(Q(v),Q(col==0 and i==0)) for i,v in enumerate((D0[0],0,0,0,1,0))],
       [Dual(Q(v),Q(col==1 and i==0)) for i,v in enumerate(
           (Q(-1,4),Q(1,5),Q(1,7),Q(1,3),0,Q(-1,6)))]]
    results=[]
    for e in range(3):
        results.append(([],[],[],[],[]))
    for n in range(N+1):
        acc=[Dual(Q(0),Q(0)) for _ in range(6)]
        for e,(z,s,r,f,g) in enumerate(results):
            u,v=E[e]
            z.append([u*q[n][i]+v*q[n][i+3] for i in range(3)])
            s.append(sum(z[k][i]*z[n-k][i] for k in range(n+1) for i in range(3)))
            if n==0:
                r.append(Dual(D0[e],s[0].d/(2*D0[e])))
                assert r[0]*r[0]==s[0]
            else:
                r.append((s[n]-sum(r[k]*r[n-k] for k in range(1,n)))/(2*r[0]))
            # f=1/r, g=1/r^3
            f.append((Dual(Q(n==0),Q(0))-sum(r[k]*f[n-k] for k in range(1,n+1)))/r[0])
            g.append((f[n]-sum(s[k]*g[n-k] for k in range(1,n+1)))/s[0])
            for i in range(3):
                b=sum(z[k][i]*g[n-k] for k in range(n+1))
                for j in range(2):
                    acc[3*j+i]+=A[e][j]*b
        if n+2<=N:
            q.append([a/((n+1)*(n+2)) for a in acc])
    return results


def conv(a,b,n):
    return sum(a[i]*b[n-i] for i in range(n+1))


def transfer(N,data):
    # J[n]=[t^n] A'(q(t)), K includes two integrations with zero initial data.
    size=6*(N+1)
    K=[[Q(0)]*size for _ in range(size)]
    out=[[Q(0)]*size for _ in range(N+1)]
    for e,(zz,_,_,ff,gg) in enumerate(data):
        z=list(zip(*[[w.x for w in row] for row in zz]))
        f,g=([w.x for w in wlist] for wlist in (ff,gg))
        r2=[conv(f,f,n) for n in range(N+1)]
        r5=[conv(r2,g,n) for n in range(N+1)]
        for i in range(3):
            if e==0:
                for n in range(N+1):
                    for k in range(n+1):
                        out[n][6*k+i]=conv(z[i],f,n-k)
            for j in range(3):
                m=[conv(z[i],z[j],n) for n in range(N+1)]
                for d in range(N-1):
                    a=(int(i==j)*g[d]-3*conv(m,r5,d))
                    for k in range(N-d-1):
                        n=k+d+2
                        for I in range(2):
                            for J in range(2):
                                K[6*n+3*I+i][6*k+3*J+j]+=A[e][I]*E[e][J]*a/(n*(n-1))
    return K,out
def determinant(M):
    sign=Q(1)
    for j in range(len(M)):
        k=next((i for i in range(j,len(M)) if M[i][j]),None)
        if k is None:
            return Q(0)
        if j!=k:
            M[j],M[k]=M[k],M[j]
            sign=-sign
        pivot=M[j][j]
        sign*=pivot
        for i in range(j+1,len(M)):
            if M[i][j]:
                ratio=M[i][j]/pivot
                for n in range(j,len(M)):
                    M[i][n]-=ratio*M[j][n]
    return sign


def run(N=8):
    if type(N) is not int or N<2:
        raise ValueError("integer degree at least two required")
    direct=[jet(N,i) for i in (0,1)]
    K,out=transfer(N,direct[0])
    M=[[int(i==j)-v for j,v in enumerate(row)] for i,row in enumerate(K)]
    assert determinant([row[:] for row in M])==1
    values=[]
    for i,data in enumerate(direct):
        series=[]
        for n in range(N+1):
            size=6*(max(n,i)+1)
            mark=[r[:size] for r in M[:size]]
            mark[6*i]=[v-b for v,b in zip(mark[6*i],out[n])]
            a=1-determinant(mark)
            assert a==data[0][2][n].d
            series.append(a)
        values.append(series)
    assert values[0][:2]==[1,0] and values[1][:2]==[0,1]
    return values


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    a,b=run()
    print("position terms 0:4",*a[:4])
    print("velocity terms 0:4",*b[:4])
    print("PASS two Newton channels, 18 marked determinants vs dual derivatives (degree 0..8)")
