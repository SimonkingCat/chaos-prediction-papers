"""One depth-four and 30 depth-five directions cannot cover at the R83 limit.
Uses only exact rational/integer arithmetic. See OneShort.md for geometric steps.
"""
from math import isqrt, factorial
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "direction"))
try:
    from bits import Q, I, PI, g, gp, maxarea
    from upper32 import optimum
    from cap import BAD, margin
    from tri_disk import check_disks
finally:
    sys.path.pop(0)

if not __debug__:
    raise RuntimeError("Run without -O")
F=10**12
TOP=3141592653590
SS=200641000000
LL=286153300000
P=701167000000
# e in thousandths; rows: slope in 10^-7, three wedge bounds in 10^-5.
ROWS={
54: [(343615,3527,4078,4078),(125983,2807,6523,2856),(-89772,2121,5017,5017)],
75: [(290723,4128,3653,3653),(74702,3350,6012,2463),(-138053,2588,4513,4513)],
130:[(144546,5972,2666,2666),(-68483,5047,4817,1580),(-273763,4075,3350,3350)]}
# Lower bounds on weighted face slack, in millionths.
GAPS={54:(500,2000,6000),75:(-4000,-1000,6800),130:(-1350,300,5000)}
EXTERIOR={54:(8150,6495,10860),75:(6950,5320,9520),130:(4090,2620,6270)}

@lru_cache(None)
def enclosure(x,y):
    # Taylor degrees 24/25 at the midpoint, then 1-Lipschitz extension.
    t=(x+y)//2
    z=F
    a=b=0
    for n in range(26):
        if n%2:b+=z if n%4==1 else -z
        else:a+=z if n%4==0 else -z
        z=z*t//((n+1)*F)
    # Fixed-point term error <= n*exp(3.15) < 25*n quanta.
    # Bound the 26-term sum by 26*26*25 and the Taylor tail by 1.
    err=18000+y-t
    return max(0,b-err),min(F,b+err),max(-F,a-err),min(F,a+err)

def ceildiv(x,y):
    return -((-x)//y)

def atan_lower(z):
    # Half-angle, then degree-eleven alternating lower polynomial.
    t=z*F//(F+isqrt(F*F+z*z)+1)
    assert 0<=2*t<=F
    return 2*sum(((-1)**i*t**(2*i+1))//((2*i+1)*F**(2*i)) for i in range(6))

def verify_edge(A,B,C,limit,small=False):
    # For x=pi-beta and p=tan(Rs/2)/tan(Rl/2), certify
    # A atan(p v^2 sin(x)/(1-p v^2 cos(x))) - B atan(p sin(x)/(1+p cos(x))) - C x < limit.
    # SS uses p=1, B=0 and v=SS/F. Other edges allow 0<=p<=P/F, v=LL/F.
    assert A>0 and B>=0
    U=ceildiv(A.numerator*F,A.denominator)
    V=B.numerator*F//B.denominator
    W=C.numerator*F//C.denominator
    L=limit.numerator*F//limit.denominator
    stack=[(0,TOP,F,F) if small else (0,TOP,0,P)]
    count=0
    while stack:
        x,y,p,q=stack.pop()
        count+=1
        sl,sh,cl,ch=enclosure(x,y)
        r=q*(SS if small else LL)**2
        w=ceildiv(r*sh*F,F**4-r*ch)
        assert 0<=w<=F//10
        hi=w-w**3//(3*F**2)+ceildiv(w**5,5*F**4)
        low=atan_lower(p*sl*F//(F**2+p*ch)) if V else 0
        if U*hi-V*low-W*(x if W>=0 else y)<L*F:
            continue
        if y-x>4*(q-p):
            assert y-x>1,(x,y,p,q,limit)
            m=(x+y)//2
            stack.extend(((x,m,p,q),(m,y,p,q)))
        else:
            assert q-p>1,(x,y,p,q,limit)
            m=(p+q)//2
            stack.extend(((x,y,p,m),(x,y,m,q)))
    return count

def verify():
    c=optimum()
    l=Q('0.8486276')
    assert margin(BAD,8,4*Q('.00095496179'),l)[1]<0
    u2=(1-c)/(1+c)
    v2=(1-l)/(1+l)
    assert u2<Q(SS,F)**2 and v2<Q(LL,F)**2 and u2/v2<Q(P,F)**2
    assert PI<Q(TOP,F)<Q('3.15')
    assert Q('3.15')**26/factorial(26)<Q(1,F)
    assert sum(Q('3.15')**i/factorial(i) for i in range(27))<25
    # Small-angle area bound for either small vertex in an SSL face.
    z=Q(SS,F);w=Q(LL,F)
    r=2*z/(1-z*z)*(z+w)/(1-z*w)
    assert 2*r/(1+r)<Q('0.36')
    # Upper bound 2 asin(z^2) for an exterior SS wedge.
    assert 4*z**4<Q('.081')**2*(1-z**4)
    u=2*g(2*PI/5,1/c)
    v=PI-2*u
    a,b=gp(u,c),gp(v,c)
    lam=2*(b-a)/(2*b-a)
    beta=Q('.061')
    A=PI/15-2*PI*lam/3+2*beta
    G=6*beta-2*PI*lam
    mu=(2*A+4*G)/(2*PI)
    assert Q('.05347')<lam<Q('.053471')
    assert Q('.030')<G<Q('.031') and beta-G>Q('.030')
    assert Q('.08')<mu<Q('.09') and 2*A-G>Q('.40')
    M=maxarea(c)
    assert A-M>Q('.006')
    assert A-3*beta-(1-lam)*M+PI*lam>Q('.0024')
    t=I('.92538');s=PI-2*t
    bound=2*(2-lam)*g(t,c)+2*g(s,c)-PI+PI*abs((2-lam)*gp(t,c)-2*gp(s,c))
    assert A-beta-bound>Q('.0014')
    a=2-lam
    t=I('1.53053');s=I('1.87588')
    bound=a*g(t,c)+2*g(s,c)+a/2*(PI-t-s)-PI+PI*(abs(a*gp(t,c)-a/2)+abs(2*gp(s,c)-a/2))
    assert A-beta-bound>Q('.0014')
    count=0
    for e,deg in [(54,6),(75,7),(130,8)]:
        h=Q(e,1000)
        base=A-G-2*PI*(h-mu)/deg
        for k,(slope,*caps) in enumerate(ROWS[e]):
            m=Q(slope,10**7)
            lo=Q('.05347')
            a,b=(lo if k==2 else Q(0)),(lo if k else Q(0))
            caps=[Q(t,10**5) for t in caps]
            count+=verify_edge(2-a-b,Q(0),m+(a+b)/2,caps[0],True)
            for weight,cap in zip((a,b),caps[1:]):
                count+=verify_edge(2-weight-h,h-weight,m+weight,cap)
            target=base-k*beta-Q(GAPS[e][k],10**6)
            assert sum(caps)+m*PI<target,(e,k)
            # Exterior case, project pole onto the triangle.
            coeff=[Q(1),Q('.853'),1-lo][k]
            penalty=h if k<2 else h-lo
            width=Q(EXTERIOR[e][k],10**5)
            count+=verify_edge(2*coeff-penalty,penalty,Q(0),width)
            edge=max(2*width,width+Q('.081')*coeff)
            assert edge-(PI*lo if k==2 else 0)<target,(e,k)
    print('PASS weighted equal and unequal faces, checked rectangles',count)
    check_disks()

if __name__=='__main__':
    verify()
