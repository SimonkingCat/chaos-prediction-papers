"""Certify continuous correlated families, using rational bounds throughout."""
from fractions import Fraction as Q
from functools import lru_cache
from cap import limits, BAD, CENTER, T

if not __debug__:
    raise RuntimeError("Enable assertions")
A,B,C=BAD,CENTER,(Q(1,3125),Q(1,125))
D=Q(373,500)
ARC=(A,B)
OCTANT=(A,B,C)
BOX=(A,A)
GRID=10**8

def constants():
    # R82 outward enclosures d12(T) for A, B, (+X,+V).
    assert T==Q(1,64)
    X,V=-A[0],-A[1]
    assert X==Q(1,2500) and V==Q(1,100) and B==(0,0)
    assert C==(4*X/5,4*V/5)
    low=(Q('0.74475074894408'),Q('0.74530778861287'))
    high=(Q('0.74475074894409'),Q('0.74530778861288'),Q('0.74586482691822'))
    gain=Q('0.99')*(X+T*V)
    low+= (low[1]+4*gain/5,)
    hi=high[:2]+(high[2]-gain/5,)
    s,m,q=Q('0.0065'),Q('0.99997'),Q('0.0011')
    assert (T/4+3*T*T)/Q('0.72')<s and s*s+m*m<1
    L=sum(6/Q(r)**3 for r in ['0.72','0.975','1.224'])
    assert L<26 and 26*T*T/6/(1-35*T*T)<q
    def upper(d,c,h):
        return d+h*(c+s+q)+h*h/Q('1.44')
    def lower(d,c,h,beta=1):
        return d+h*(m*c-s*beta-q)
    assert max(upper(d,Q(1,10),T/8) for d in hi)<D
    assert upper(hi[0],Q('0.708'),7*T/64)<D and 2*Q('0.708')**2>1
    assert upper(hi[0],Q('0.58'),T/8)<D and 3*Q('0.58')**2>1
    assert lower(low[0],Q('0.70'),T/8)>D and 2*Q('0.70')**2<1
    c=(Q('0.858'),Q('0.480'),Q('0.180'))
    beta=(Q('0.514'),Q('0.878'),Q('0.984'))
    assert sum(t*t for t in c)<1
    assert all(x*x+y*y>=1 for x,y in zip(c,beta))
    assert all(lower(d,x,6*T/64,y)>D for d,x,y in zip(low,c,beta))
    print("PASS analytic checks, price 6 on both correlated sets, outer arc 8, outer octant infeasible")
    # One noisy bit attains the full axial deadline. The three upper numerators are from R82.
    assert 10*gain>Q('1.009')*T/8*Q('1.01')
    assert 2/(1+Q('0.99'))<Q('1.01')**2 and Q('0.99')**2<=1-Q('0.1')**2
    assert Q('0.45')+Q('0.35')==Q('0.8') and Q('0.45')-Q('0.35')==Q('0.1')
    assert 3*Q('0.577')**2<1 and 1-Q('0.8')**2>Q('0.577')**2
    for j,tick in enumerate((77350,141155,189022),6):
        h=(T-Q(tick,2**25))*j/64
        assert lower(low[1],Q('0.577'),h)>D
    print("PASS one bit under noise 7/20 attains all three R82 axial deadlines")
    # Exact message counts now for the outer octant.
    assert 12**2>194*Q('0.858')**2 and 17**2>=2*12**2 and 22**2>=3*12**2
    assert lower(low[0],Q(2,3),T/8)>D
    assert (2-Q('0.75'))**2<4*(1-Q('0.75')**2)
    print("PASS minimum messages on outer octant at time zero for 6, 7, 8: 3, 3, 2")

@lru_cache(maxsize=None)
def cap(p,j,k):
    b=limits(p,j,Q(k,GRID))
    if b is None:
        raise ArithmeticError("Expected a resolved cap")
    assert Q(1,10)<b[0]<=b[1]<1
    return b

def outward(x,n=6):
    base=10**n
    a,b=x
    return f"[{int(a*base)}, {-int((-b*base)//1)}]/{base}"

def check_root(name,points,j,lo,hi):
    assert 0<=lo<hi<T*GRID and hi-lo<=99
    L=[cap(p,j,lo) for p in points]
    R=[cap(p,j,hi) for p in points]
    assert sum(h*h for _,h in L)<1<sum(l*l for l,_ in R)
    d=[(v[0],w[1]) for v,w in zip(L,R)]
    assert all(a<b for a,b in d)
    print(name,j,'deadline in',lo,hi,'/',GRID,'direction',*(outward(z) for z in d))
    return lo,hi

def main():
    constants()
    arc=[check_root("arc",ARC,j,k-1,k+2) for j,k in enumerate((34420,252502,416129),6)]
    octant=[check_root("octant",OCTANT,j,k-1,k+2) for j,k in enumerate((10776,232221,398375),6)]
    box=check_root("outer arc",BOX,8,144050,144053)
    assert arc[0][1]<box[0]<box[1]<octant[1][0]
    assert all(o[1]<a[0] for o,a in zip(octant,arc))
    assert all(x[1]<y[0] for z in [arc,octant] for x,y in zip(z,z[1:]))
    print("PASS all seven brackets certified by strict opposite signs")
if __name__=='__main__':
    main()
