"""Rational forward enclosures for a single velocity impulse. See Intervention.md."""
from math import isqrt
from fractions import Fraction as Q

if not __debug__:raise RuntimeError("enable assertions")
S=10**18
GRID=2**25
T=GRID//64
H=GRID//65536
D=373*S//500
def rnd(n,d):
    return (n+d//2)//d

def acceleration(z):
    f=[]
    for i in (0,3,6):
        r2=sum(t*t for t in z[i:i+3])
        assert (7*S//10)**2<=r2<=(2*S)**2
        # floor(S / |z/S|^3) via integer square root
        q=isqrt(S**8//r2**3)
        f.append([rnd(t*q,S) for t in z[i:i+3]])
    p,q,r=f
    return ([-3*u-3*v+3*w for u,v,w in zip(p,q,r)]
            +[-2*u-4*v-2*w for u,v,w in zip(p,q,r)]
            +[u-v-5*w for u,v,w in zip(p,q,r)])

def endpoint(j,tau):
    assert 0<=j<=8 and 0<=tau<=T
    z=[3*S//4,0,0,0,S,0,-3*S//4,S,0]
    v=[rnd(a*S,b) for a,b in ((-1,4),(1,5),(1,7),(1,3),(0,1),(-1,6),
                               (7,12),(-1,5),(-13,42))]
    steps=0
    for interval in (0,1):
        if interval:
            v[0]+=j*S//64
            v[6]-=j*S//64
        left=tau if not interval else T-tau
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

# E_n <= (1+10 h) E_{n-1} + 60 h^3 + 8/S, E_0 <= 1/S.
hmax=Q(1,65536)
bound=(Q(1,S)+60*Q(1,64)*hmax**2+Q(8*1025,S))/(1-Q(10,64))
E=300_000_000
assert bound+Q(1,S)<Q(E,S)<Q(1,1000)
assert Q(9,8)+Q(24,64)<=Q(3,2) and Q(3,128)<Q(3,100)
rho=Q(72,100)
assert 12/rho**2<24 and 24/Q(7,10)**3<70
assert 12*(24*(Q(3,2)**2)/rho**4 + 2*24/rho**3)<5000
assert 1-(Q(3,100)/rho)**2>Q(999,1000)**2
assert Q(70,2*64**2)/(1-Q(70,2*64**2))<Q(9,1000)

def stamp(t):
    return f'{t}/{GRID} ({t/GRID:.11f})'
def certify():
    v=endpoint(0,0)
    assert v-E<=745307788642*10**6 and v+E>=745307788583*10**6
    print('Absolute endpoint radius <',Q(E,S),'on every mesh used')
    for j in range(3):
        assert endpoint(j,0)+E<D
    print('Costs 0, 1, 2 fail even at date zero')
    intervals=[]
    for j in range(3,9):
        lo,hi=0,T
        assert endpoint(j,lo)-E>D and endpoint(j,hi)+E<D
        while hi-lo>1:
            m=(lo+hi)//2
            x=endpoint(j,m)
            if x-E>D:lo=m
            elif x+E<D:hi=m
            else:
                lo,hi=m-1,m+1
                break
        assert hi-lo<=2 and endpoint(j,lo)-E>D and endpoint(j,hi)+E<D
        intervals.append((lo,hi))
        print('Cost',j,'last safe impulse time strictly between',stamp(lo),'and',stamp(hi))
    assert intervals[2][1]<T//2<intervals[3][0]
    assert all(a[1]<b[0] for a,b in zip(intervals,intervals[1:]))
    assert intervals[-1][1]*128<14618727*4
    print('PASS minimum cost now = 3, at T/2 = 6, wait beyond final bound is too late')
if __name__=='__main__':certify()
