"""R82. Certified common actions for rectangular initial data, Python 3.10+."""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import sys
if __package__:
    from ..analytic.impulse import S, GRID, H, T, E, D, rnd, acceleration, isqrt, endpoint as original
else:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'analytic'))
    from impulse import S, GRID, H, T, E, D, rnd, acceleration, isqrt, endpoint as original

if not __debug__:
    raise RuntimeError("Run without -O")
DT=Q(T,GRID)
X,V=Q(1,2500),Q(1,100)
EX,EV=Q(1,50000),Q(1,1000)
BAD,BASE,GOOD=(-X,-V),(Q(0),Q(0)),(X,V)

@lru_cache(maxsize=2048)
def distance(delta,nu,j=0,tau=0,end=T):
    """Floor of estimated final distance in units 1/S. Add +/- E for rigor."""
    assert -X<=delta<=X and -V<=nu<=V
    assert 0<=j<=8 and 0<=tau<=end<=T
    assert all(isinstance(k,int) for k in (j,tau,end))
    def fixed(a):
        return rnd(a.numerator*S,a.denominator)
    x,a=Q(3,4)+delta, -Q(1,4)+nu
    z=[fixed(x),0,0,0,S,0,-fixed(x),S,0]
    v=list(map(fixed,(a,Q(1,5),Q(1,7),Q(1,3),0,-Q(1,6),
                       Q(1,3)-a,-Q(1,5),-Q(13,42))))
    steps=0
    for interval in (0,1):
        if interval:
            v[0]+=j*S//64
            v[6]-=j*S//64
        left=tau if not interval else end-tau
        while left:
            h=min(H,left)
            mid=[x+rnd(h*y,2*GRID) for x,y in zip(z,v)]
            a=acceleration(z)
            b=acceleration(mid)
            z=[x+rnd(h*(2*GRID*y+h*u),2*GRID**2) for x,y,u in zip(z,v,a)]
            v=[y+rnd(h*u,GRID) for y,u in zip(v,b)]
            left-=h
            steps+=1
    assert steps<=1025
    return isqrt(sum(u*u for u in z[:3]))

def fee(x,tau=0):
    """Exact cheapest action, None for infeasible. Refuse unresolved ties."""
    for j in range(9):
        w=distance(*x,j,tau)
        if w-E>=D:
            return j
        if w+E>=D:
            raise ArithmeticError("Unresolved boundary, refine the integration")
    return None

def bracket(f,err):
    """At the ends certify strict opposite signs. The proof establishes uniqueness."""
    i,k=0,T
    assert f(i)>err and f(k)<-err
    while k-i>1:
        m=(i+k)//2
        b=f(m)
        if b>err:i=m
        elif b< -err:k=m
        else:
            i,k=m-1,m+1
            while i>0 and f(i)<=err:i-=1
            while k<T and f(k)>=-err:k+=1
            break
    assert k-i<=4 and f(i)>err and f(k)<-err
    return (i,k)

def cutoff(x,j):
    if distance(*x,j)+E<D:
        return None
    return bracket(lambda t:distance(*x,j,t)-D,E)

def stamp(bounds):
    if bounds is None:return 'infeasible'
    a,b=bounds
    return f'({a}, {b}) / {GRID}  [{a/GRID:.11f}, {b/GRID:.11f}]'

def constants():
    rho=Q(72,100)
    assert 1+Q(1,8)+24*DT<=Q(3,2)
    assert Q(3,2)*DT+X<Q(3,100) and Q(3,2)*DT<Q(25,1000)
    assert Q(599,1000)**2+Q(1,5)**2+Q(13,42)**2<1
    assert Q(7,12)+V<Q(599,1000)
    assert Q(999,1000)*(Q(24,100)-Q(1,8))>Q(3,2)*Q(3,100)/rho
    assert Q(3,100)**2/rho**2 < 1-Q(999,1000)**2
    alpha=35*DT**2
    assert alpha/(1-alpha)<Q(9,1000)
    assert Q(999,1000)-Q(9,1000)==Q(99,100)

def audit():
    constants()
    for j,t in ((0,0),(3,0),(6,T//2),(8,338485)):
        assert distance(*BASE,j,t)==original(j,t)
    print("PASS zero uncertainty matches the R81 integrator")
    for title,p in [('low',BAD),('center',BASE),('high',GOOD)]:
        print(title,'natural contact',stamp(bracket(lambda t:distance(*p,end=t)-D,E)))
    print('Prediction limit',stamp(bracket(
        lambda t:S//1000-distance(*GOOD,end=t)+distance(*BAD,end=t),2*E)))
    assert fee(BAD)==6 and fee(GOOD)==1
    bounds={j:cutoff(BAD,j) for j in (6,7,8)}
    for j,b in bounds.items():
        print('Robust budget',j,stamp(b))
    assert bounds[6][1]<bounds[7][0]<bounds[7][1]<bounds[8][0]<bounds[8][1]<T//2
    cases=[('none',BAD,6,None),('X',(-EX,-V),4,8),
           ('V',(-X,-EV),5,None),('XV',(-EX,-EV),3,6),
           ('exact',BASE,3,6),('best',GOOD,1,2)]
    for name,p,now,half in cases:
        assert fee(p)==now and fee(p,T//2)==half
        print(name,'cost now/half',now,half,'deadline 8',stamp(cutoff(p,8)))
    print("PASS endpoint enclosures. Uniform order is established in Robust.md.")

if __name__=='__main__':
    audit()
