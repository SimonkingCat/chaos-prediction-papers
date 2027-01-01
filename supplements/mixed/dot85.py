"""Weighted face bounds with shared edge corrections. See Dot.md."""
from math import pi, sin, cos, isqrt
from fractions import Fraction as Q
from functools import lru_cache
from faces85 import (F, TOP, V, upper, bounds, pars, estimate, up, verify,
                     limit, bound, table)

if not __debug__:
    raise RuntimeError("Run without -O")


def dist_upper(k,v,p,q,cl,ch):
    # k * (1 - dot), times F in addition to the scale of k.
    a = F**2+p*p+2*min(p*cl,q*cl)
    b = F**2+q*q+2*max(p*ch,q*ch)
    z,r = (b,p) if k>=0 else (max(a,0),q)
    return up(2*k*F**3*v*v*z,(F**2+v*v)*(F**4+r*r*v*v))


def dangle(A,B,C,v,p,k,x,y):
    sl,sh,cl,ch=bounds(x,y)
    r=p*v*v
    def u(c):
        return A*r*(c*F**2-r)//(F**6-2*r*c*F**2+r*r)
    def w(c):
        return B*p*(c+p)//(F**2+2*p*c+p*p) if B else 0
    def d(s):
        return 4*k*r*s*F**2//((F**2+v*v)*(F**4+p*p*v*v))
    dl,dh=d(sl),d(sh)
    return max(abs(u(cl)-w(ch)-C-max(dl,dh)-2),abs(u(ch)-w(cl)-C-min(dl,dh)+1))


def rising(A,B,v,k,p,q,x,y):
    sl,sh,cl,ch = bounds(x,y)
    mn=min(p*cl,q*cl)
    w=F**2+2*mn+p*p
    if B and w<=0:
        return False
    d=A*v*v*F**4//(F**6-2*v*v*mn*F**2+q*q*v**4)
    if B:
        d-=up(B*F**2,w)
    d=d*(sl if d>=0 else sh)//F
    # N = p(1-v^2) + c(1-p^2 v^2).
    z,t=(p,cl) if k>=0 else (q,ch)
    h=(p if (k>=0)==(t<0) else q)
    n=z*F**2*(F**2-v*v)+t*(F**4-h*h*v*v)
    r=(q if k*n>=0 else p)
    d+=4*k*v*v*n*F**3//((F**2+v*v)*(F**4+r*r*v*v)**2)
    return d>=0


@lru_cache(None)
def check(A,B,C,v,q,fixed,k,lim):
    if not k:
        return verify(A,B,C,v,q,fixed,lim)
    assert 0<A<=3*F and 0<=B<F and q<=F
    if min(0,C*TOP)+F*lim<=0:
        return False
    stack=[(0,TOP,q if fixed else 0,q)]
    count=0
    while stack:
        x,y,p,q=stack.pop()
        count+=1
        if p<q and rising(A,B,v,k,p,q,x,y):
            p=q
        t=(x+y)//2
        if p==q:
            value=upper(A,B,C,q,p,v,t,t)+dangle(A,B,C,v,p,k,x,y)*(y-t)
            _,_,cl,ch=bounds(t,t)
        else:
            value=upper(A,B,C,q,p,v,x,y)
            _,_,cl,ch=bounds(x,y)
        value+=dist_upper(k,v,p,q,cl,ch)
        if value<F*lim:
            continue
        if count>1000 or max(y-x,q-p)<16:
            return False
        if y-x>=4*(q-p):
            stack.extend(((x,t,p,q),(t,y,p,q)))
        else:
            mid=(p+q)//2
            stack.extend(((x,y,p,mid),(x,y,mid,q)))
    return True


def proposal(ls,r,K):
    x=[pi/3]*3
    edges=[pars(j,(j+1)%3,ls,r,0,False) for j in range(3)]
    for _ in range(8):
        ds=[]; cs=[]
        for z,(A,B,C,v,p,_),k in zip(x,edges,K):
            c=cos(z)
            y=p*v*v/F**3
            p=p/F
            v=v/F
            U=1-2*y*c+y*y
            W=1+2*p*c+p*p
            L=4*k*y/((1+v*v)*(1+p*p*v*v))
            ds.append(A*y*(c-y)/U-B*p*(c+p)/W-C-L*sin(z))
            cs.append(min(-1e9,-sin(z)*(A*y*(1-y*y)/U**2-B*p*(1-p*p)/W**2)-L*c))
        d=sum(u/v for u,v in zip(ds,cs))/sum(1/v for v in cs)
        x=[max(.0001,min(pi-.0001,z+(d-u)/v)) for u,v,z in zip(ds,cs,x)]
    caps=[]
    slope=round(d)
    for z,params,k in zip(x,edges,K):
        A,B,C,v,p,_=params
        h=estimate(z,params)-slope*z
        v=v/F
        p=p/F
        h+=2*k*v*v*(1+p*p+2*p*cos(z))/((1+v*v)*(1+p*p*v*v))
        caps.append(round(h)+30000)
    return caps,slope


def pay(params,lim):
    if check(*params,lim):
        return lim
    step=100000000
    while not check(*params,lim+step):
        step*=3
        assert step < 3*F
    lo,hi=lim,lim+step
    while hi-lo>F//10**5:
        t=(lo+hi)//2
        if check(*params,t):
            hi=t
        else:
            lo=t
    return hi


def maxdotloss(u,v,k):
    return up(2*max(k,0)*(u+v)**2*F**2,(F**2+u*u)*(F**2+v*v))


@lru_cache(None)
def angular(t):
    r,ls=zip(*t)
    ls=tuple(x*10**6 for x in ls)
    caps,slope=proposal(ls,r,(0,0,0))
    ext=[]
    for j in range(3):
        par=pars(j,(j+1)%3,ls,r,slope,True)
        ext.append(limit(par,caps[j]+F//4000))
    return sum(ext)-min(ext)+up(slope*(TOP if slope>=0 else TOP-1),F)


@lru_cache(None)
def exterior(t,K):
    r,h=zip(*t)
    a=tuple(Q(w,10**6) for w in h)
    R=[Q(V[i],F) for i in r]
    C=[Q("0.8486276") if i else Q("0.92260219454") for i in r]
    lo=min(a)
    base=Q(angular(t),F)+lo*Q(TOP,F)
    coeff=1-lo
    for j in range(3):
        u,v,w=R[j],R[j-1],R[j-2]
        z=(u+v)*(u+w)/((1-u*v)*(1-u*w))
        coeff-=(a[j]-lo)*(1+z)/(2*z)
    neg=tuple(max(-k,0) for k in K)
    rate=Q(isqrt(sum(neg[j]*neg[j-1] for j in range(3))),F)*(sum(C)**2-1)/4
    if coeff<=0:
        ans=-lo*Q(TOP-1,F)
    else:
        ans=max(0,base)*max(0,1-rate/coeff)-lo*Q(TOP-1,F)
    return up(ans.numerator*F,ans.denominator)


@lru_cache(None)
def weighted(t,k):
    """Bound E - sum(lambda_i*angle_i) - sum(kij*dot(i,j)).
    Vertices are (0 or 1, weight), weights and edge charges are in millionths.
    Order of k is edges 01, 12, 20. Result is in units of 1e-12.
    """
    assert len(k)==len(t)==3 and all(type(n) is int for n in k)
    assert all(r in (0,1) and type(w) is int for r,w in t)
    if not any(k):
        return bound(t)
    r,ls=zip(*t)
    ls=tuple(x*10**6 for x in ls)
    K=tuple(n*10**6 for n in k)
    caps,slope=proposal(ls,r,K)
    ext=exterior(t,K)
    for j in range(3):
        u=(j+1)%3
        par=pars(j,u,ls,r,slope,False)
        if r[j]!=r[u] and K[j]:
            par=par[:-1]+(False,)
        caps[j]=pay((*par,K[j]),caps[j])
        ext+=maxdotloss(V[r[j]],V[r[u]],K[j])
    return max(sum(caps)+up(slope*(TOP if slope>=0 else TOP-1),F),ext)-sum(K)
