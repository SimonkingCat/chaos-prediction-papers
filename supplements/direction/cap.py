"""Verified worst-roll response of the R82 family. Python 3.10+, no numerical libraries."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, hypot
if not __debug__:
    raise RuntimeError("Run without -O")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"uncertainty"))
try:
    import segments as sg
    from certified_series import S,T,D,enc,add
finally:
    sys.path.pop(0)

X,V=Q(1,2500),Q(1,100)
BAD,CENTER,GOOD=(-X,-V),(Q(0),Q(0)),(X,V)
I=range(3)
UNIT=10**22
H=Q(1,256)
Z=Q(0)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def root(x):
    assert x>=0
    return Q(isqrt((x.numerator*UNIT**2)//x.denominator),UNIT)

def snap(x):
    return Q(round(x*UNIT),UNIT)

def degree(time):
    for n in range(8,96):
        if sg.tails(time,n)[0]<Q(1,10**21):
            return n
    raise ArithmeticError('order limit')

@lru_cache(maxsize=32)
def start(p):
    d,h=p
    assert abs(d)<=X and abs(h)<=V
    q=((0,0,0),(Q(3,4)+d,0,0),(0,1,0))
    v=((0,0,0),(h-Q(1,4),Q(1,5),Q(1,7)),(Q(1,3),0,-Q(1,6)))
    return sg.series(*([[enc(x) for x in row] for row in m] for m in (q,v)),82)

def endpoint(q,v,dt,vel):
    changed=[row[:] for row in v]
    for k in I:
        changed[1][k]=add(changed[1][k],enc(vel[k]))
    qend=sg.at(sg.series(q,changed,degree(dt)),dt)
    x=sg.edge(qend,0,1)
    a=[snap(Q(l+r,2*S)) for l,r in x]
    assert all(max(abs(x[i][k]-a[i]*S) for k in (0,1))*10**18<S for i in I)
    return a

@lru_cache(maxsize=128)
def model(p,t):
    a=start(p)
    assert 0<=t<T
    dt=T-t
    q,v=sg.at(a,t),sg.at(a,t,True)
    def probe(i=-1,j=-1,sgn=1):
        return endpoint(q,v,dt,[sgn*H*((k==i)+(k==j)) for k in I])
    x0=probe()
    plus=[probe(i) for i in I]
    minus=[probe(i,sgn=-1) for i in I]
    M=[[ (plus[i][k]-minus[i][k])/(2*H) for i in I] for k in I]
    A=[[[Z for _ in I] for _ in I] for _ in I]
    for i in I:
        for k in I:
            A[k][i][i]=(plus[i][k]+minus[i][k]-2*x0[k])/H**2
        for j in range(i):
            pair=probe(i,j)
            for k in I:
                A[k][i][j]=A[k][j][i]=(pair[k]-plus[i][k]-plus[j][k]+x0[k])/H**2
    assert dot(x0,x0)<Q(79,100)**2
    assert sum((M[k][i]-(dt if k==i else 0))**2 for k in I for i in I)<(dt/100)**2
    assert sum(z*z for mat in A for row in mat for z in row)<(dt**2/20)**2
    return x0,M,A

def evalpoly(poly,b):
    x0,M,A=poly
    ab=[[dot(row,b) for row in mat] for mat in A]
    x=[x0[k]+dot(M[k],b)+dot(ab[k],b)/2 for k in I]
    g=[sum(x[k]*(M[k][i]+ab[k][i]) for k in I) for i in I]
    return dot(x,x),g

def error(dt,u):
    eta=Q(2,10**18)
    a=Q(700,6)*dt**5
    em=eta/H+a*H**2
    ea=4*eta/H**2+5*a*H
    return eta+2*u*em+Q(3,2)*u**2*ea+a*u**3

def direction(poly,axis,r,mu):
    # Float iterations propose a point only. Recover a rational point on the circle.
    x,M,A=poly
    x=list(map(float,x))
    M=[list(map(float,row)) for row in M]
    A=[[list(map(float,row)) for row in mat] for mat in A]
    w=(1.,0.)
    for _ in range(8):
        b=[float(axis),float(r)*w[0],float(r)*w[1]]
        _,g=evalpoly((x,M,A),b)
        y,z=[float(mu)*b[i]-g[i] for i in (1,2)]
        h=hypot(y,z)
        if not h:break
        w=y/h,z/h
    sign=1 if w[0]>=0 else -1
    k=Q(round(10**9*w[1]/(1+abs(w[0]))),10**9)
    return sign*(1-k*k)/(1+k*k),2*k/(1+k*k)

@lru_cache(maxsize=10000)
def margin(p,j,t,c):
    """Bounds for the minimum over all transverse rolls of d12(T)-D."""
    if any(type(x) not in (int,Q) for x in (*p,j,t,c)):
        raise TypeError("Use Fraction or int for certified arguments")
    t,c=Q(t),Q(c)
    assert 0<=j<=8 and -1<=c<=1 and 0<=t<T
    poly=model(p,t)
    dt,u=T-t,Q(j,64)
    mu=Q(9,10)*dt**2
    r=root(u*u*(1-c*c))
    w=direction(poly,u*c,r,mu)
    y=[r*k for k in w]
    sq,g=evalpoly(poly,[u*c,*y])
    h=[g[i+1]-mu*y[i] for i in (0,1)]
    gap=dot(y,h)+r*(root(dot(h,h))+Q(1,UNIT))
    assert gap>=0
    eps=error(dt,u)+Q(3,UNIT)
    return root(sq-2*gap)-D-eps,root(sq)-D+eps

@lru_cache(maxsize=2048)
def limits(p,j,t):
    """Enclose the cosine threshold. None if even perfect alignment fails."""
    if any(type(x) not in (int,Q) for x in (*p,j,t)):raise TypeError("Expected rational inputs")
    assert 0<=t<=T and 0<=j<=8 and abs(p[0])<=X and abs(p[1])<=V
    if Q('0.74586482691822')+Q('1.009')*(T-t)*j/64<D:return None
    upper=margin(p,j,t,1)
    if upper[1]<0:return None
    if upper[0]<0:raise ArithmeticError("Unresolved axial boundary")
    a,b=Q(0),Q(1)
    for k in range(26):
        m=(a+b)/2
        lo,hi=margin(p,j,t,m)
        if lo>=0:b=m
        elif hi<0:a=m
        else:
            d=Q(1,2**26)
            while d<1:
                l,h=max(a,m-d),min(b,m+d)
                if margin(p,j,t,l)[1]<0 and margin(p,j,t,h)[0]>=0:return l,h
                d*=2
            raise ArithmeticError('unresolved')
    return a,b
