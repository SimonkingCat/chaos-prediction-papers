"""R85. Certified upper bounds for angularly weighted triangles.
Stdlib only. Floating point is used only to propose checkable rational bounds.
"""
from math import cos, sin, pi, atan2, isqrt, factorial
from functools import lru_cache
from itertools import combinations_with_replacement as cwr
from fractions import Fraction as Q
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

F = 10**12
TOP = 3141592653590
V = (200640964376, 286153216510)
P = 701166203277

def check_radii():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "direction"))
    try:
        from cap import margin, BAD
        from bits import PI
    finally:
        sys.path.pop(0)
    c, l = Q("0.92260219454"), Q("0.8486276")
    U, W = (1-c)/(1+c), (1-l)/(1+l)
    assert U < Q(V[0], F)**2 and W < Q(V[1], F)**2
    assert U/W < Q(P,F)**2
    assert Q(TOP-1,F) < PI < Q(TOP,F)
    assert margin(BAD, 8, 4*Q(".00095496179"), l)[1] < 0
    assert Q("3.15")**26/factorial(26)<Q(1,F)
    assert sum(Q("3.15")**i/factorial(i) for i in range(27)) < 25

def up(a,b):
    return -((-a)//b)

@lru_cache(None)
def trig(t):
    # cos and sin at t/F, same Taylor bounds as R84 one_short.py.
    c = s = 0
    z = F
    for n in range(26):
        if n % 2:
            s += z if n % 4 == 1 else -z
        else:
            c += z if n % 4 == 0 else -z
        z = z*t//((n+1)*F)
    return c,s

def bounds(x,y):
    t = (x+y)//2
    c,s = trig(t)
    err = 18000+y-t
    return max(0,s-err),min(F,s+err),max(-F,c-err),min(F,c+err)

def atan_lo(a,b):
    assert a>=0 and b>=0
    if not a:
        return 0
    if a>b:
        return (TOP-1)//2 - atan_hi(b,a)
    z = a*F//(b+isqrt(a*a+b*b)+1)
    assert z*2 <= F
    return 2*sum(((-1)**n*z**(2*n+1))//((2*n+1)*F**(2*n)) for n in range(14))

def atan_hi(a,b):
    assert a>=0 and b>0
    if a>b:
        return up(TOP,2) - atan_lo(b,a)
    z = up(a*F,b+isqrt(a*a+b*b))
    assert z*2 <= F
    return 2*sum(up((-1)**n*z**(2*n+1),(2*n+1)*F**(2*n)) for n in range(15))


def upper(A,B,C,q,p,v,x,y):
    sl,sh,cl,ch = bounds(x,y)
    r = q*v*v
    den = F**4-r*ch
    z = up(r*sh*F,den)
    assert 0 <= z <= F//10
    U = z-z**3//(3*F**2)+up(z**5,5*F**4)-z**7//(7*F**6)+up(z**9,9*F**8)
    L = atan_lo(p*sl,F**2+p*ch) if B else 0
    return A*U-B*L-C*(x if C>=0 else y)

def dx(A,B,C,p,v,x,y):
    # Given p fixed, enclose d/dx by monotonicity of both rational functions in c.
    _,_,cl,ch=bounds(x,y)
    r=p*v*v
    def u(c):
        return (A*r*(c*F**2-r)//(F**6-2*r*c*F**2+r*r))
    def w(c):
        return B*p*(c+p)//(F**2+2*p*c+p*p) if B else 0
    return max(abs(u(cl)-w(ch)-C-1),abs(u(ch)-w(cl)-C+1))

@lru_cache(None)
def verify(A,B,C,v,q,fixed,lim):
    assert 0<A<=3*F and 0<=B<F and q<=F
    stack=[(0,TOP,q if fixed else 0,q)]
    count=0
    while stack:
        x,y,p,q=stack.pop()
        count+=1
        if p<q:
            # d/dp >= 0 when this lower bound on its numerator is positive.
            _,_,cl,_=bounds(x,y)
            mn=(q if cl<0 else p)*cl
            den=(F**2+2*mn+p*p)
            lhs=A*v*v*den*F**2
            rhs=B*(F**6-2*v*v*mn*F**2+q*q*v**4)
            if lhs>=rhs:
                p=q
        t=(x+y)//2
        if p==q:
            value=upper(A,B,C,q,p,v,t,t)+dx(A,B,C,p,v,x,y)*(y-t)
        else:
            value=upper(A,B,C,q,p,v,x,y)
        if value<F*lim:
            continue
        if count>20000 or max(y-x,q-p)<16:
            return False
        if y-x>=4*(q-p):
            stack.extend(((x,t,p,q),(t,y,p,q)))
        else:
            mid=(p+q)//2
            stack.extend(((x,y,p,mid),(x,y,mid,q)))
    return True

def pars(j,k,ls,r,slope,exterior):
    if r[j]>r[k] or (r[j]==r[k] and ls[j]>ls[k]):
        j,k=k,j
    a,b=ls[j],ls[k]
    assert 0<=a<=b<F
    A=2*F-a-b
    B=b-a
    C=slope+a
    v=V[r[k]]
    q=F if r[j]==r[k] else P
    fixed=(not B)
    if not exterior and r[j]==r[k]:
        assert B%2==0
        C+=B//2
        B=0
        fixed=True
    return A,B,C,v,q,fixed

def estimate(z,params):
    A,B,C,v,p,_=params
    y=p*v*v/F**3
    return A*atan2(y*sin(z),1-y*cos(z))-B*atan2(p*sin(z),F+p*cos(z))-C*z

def guess(ls,r):
    x=[pi/3]*3
    edges=[pars(j,(j+1)%3,ls,r,0,False) for j in range(3)]
    for _ in range(9):
        ds=[]; cs=[]
        for z,(A,B,C,v,p,_) in zip(x,edges):
            c=cos(z)
            y=p*v*v/F**3
            p=p/F
            U=1-2*y*c+y*y
            W=1+2*p*c+p*p
            ds.append(A*y*(c-y)/U-B*p*(c+p)/W-C)
            cs.append(min(-1e9,-sin(z)*(A*y*(1-y*y)/U**2-B*p*(1-p*p)/W**2)))
        d=sum(u/v for u,v in zip(ds,cs))/sum(1/v for v in cs)
        x=[max(.0001,min(pi-.0001,z+(d-u)/v)) for u,v,z in zip(ds,cs,x)]
    return x,round(d)


def limit(params,lim):
    if verify(*params,lim):
        return lim
    step=2000000
    while not verify(*params,lim+step):
        step*=2
        assert step < 2*F
    lo,hi=lim,lim+step
    while hi-lo>F//10**6:
        t=(lo+hi)//2
        if verify(*params,t):
            hi=t
        else:
            lo=t
    return hi

@lru_cache(None)
def bound(t):
    # Input: triples (small=0 or large=1, lambda in millionths).
    assert len(t)==3 and all(u in (0,1) and type(v) is int for u,v in t)
    r,ls=zip(*t)
    ls=tuple(x*10**6 for x in ls)
    x,slope=guess(ls,r)
    caps=[];ext=[]
    for j in range(3):
        par=pars(j,(j+1)%3,ls,r,slope,False)
        cap=round(estimate(x[j],par))+30000
        caps.append(limit(par,cap))
    increment=min(caps)*48//100
    for j in range(3):
        par=pars(j,(j+1)%3,ls,r,slope,True)
        ext.append(limit(par,caps[j]+increment))
    b=max(sum(caps),sum(ext)-min(ext))
    return b+up(slope*(TOP if slope>=0 else TOP-1),F)

def table(coeff):
    return {t:bound(tuple(sorted(coeff[i] for i in t))) for t in cwr(range(len(coeff)),3)}
