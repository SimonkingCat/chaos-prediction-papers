"""R83. Certified spherical covering gaps for 8, 10 and 18 messages.
Only the Python standard library is used. The displayed integer vectors are
witnesses, not asserted to maximize the covering constant.
"""
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")
DEN=10**7
BOOKS={
    8: [
        ( 4463300,  2572265, -8571020),
        (-5486833, -4565615, -7003557),
        (-5908057,  7723405, -2333208),
        ( 5684900, -8158007, -1062455),
        ( 4143618, -3978667,  8185391),
        ( 8051845,  5913372,   446985),
        (-7828688, -5478770,  2948677),
        (-3120084,  5972017,  7389186),
    ],
    10: [
        ( 2801101,  1635518, -9459328),
        (-4792496, -5591822, -6764872),
        (  846903,  9655988, -2458583),
        ( 7556149, -5750836, -3135678),
        (-8381012,  4112081, -3584606),
        ( 9082610,  3887201,  1547849),
        ( -846904, -9655988,  2458583),
        (-2099503,  6363764,  7422572),
        ( 4090899, -2407461,  8801628),
        (-8257747, -2248447,  5172434),
    ],
    18: [
        (  975933,  1109930, -9890176),
        (-4296785, -4222911, -7981519),
        (  -47621,  8063077, -5914769),
        ( 5057678, -6005335, -6193208),
        (-7431794,  3705575, -5571098),
        ( 8070313,  2603879, -5299985),
        (-2154005, -9469203, -2386302),
        (-4794316,  8607704,  1709371),
        ( 9219318, -3751515,   964517),
        (-8604264, -4921867, -1319790),
        ( 4759394,  8794148,   105353),
        ( 3365119, -8922639,  3010392),
        (-9447226,  1499463,  2915735),
        ( 8425277,  3153220,  4367137),
        (-4500129, -6199517,  6427659),
        ( 1870382,  6666611,  7215120),
        ( 3598248, -2712305,  8927261),
        (-4065522,  2001683,  8914302),
    ],
}

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in [(1,2),(2,0),(0,1)])

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def cover(book,c):
    """Every supporting plane contains the ball on its inner side."""
    assert all(0<dot(v,v)<=DEN**2 for v in book)
    faces=0
    for a,b,d in combinations(book,3):
        n=cross(sub(b,a),sub(d,a))
        assert dot(n,n)>0
        h=dot(n,a)
        u=[dot(n,v)-h for v in book]
        assert min(u)<0 or max(u)>0
        if min(u)<0<max(u):
            continue
        if min(u)==0:
            h=-h
        assert h>0 and h*h > (c*DEN)**2 * dot(n,n)
        faces+=1
    assert faces==2*len(book)-4
    print("upper:",len(book),"vectors,",faces,"faces, support >",c)

# Outward Q intervals. Bound denominator size after each operation.
S=10**22
def down(x):
    return Q(x*S//1,S)

class I:
    def __init__(self,a,b=None):
        self.lo=down(Q(a))
        self.hi=-down(-Q(a if b is None else b))
        assert self.lo<=self.hi
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __add__(self,y):
        y=asI(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __sub__(self,y):
        return self+(-asI(y))
    def __rsub__(self,y):
        return asI(y)+(-self)
    def __mul__(self,y):
        y=asI(y)
        vals=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=asI(y)
        assert y.lo>0
        return self*I(1/y.hi,1/y.lo)
    def __rtruediv__(self,y):
        return asI(y)/self
    def __lt__(self,y):
        return self.hi<asI(y).lo
    def __gt__(self,y):
        return asI(y).hi<self.lo
    def __abs__(self):
        return I(0,max(abs(self.lo),abs(self.hi)))

def asI(x):
    return x if isinstance(x,I) else I(x)

def atan_small(x):
    # Alternating Taylor series, |x| <= 1/2.
    x=asI(x)
    assert abs(x).hi<=Q(1,2)
    v=I(0)
    for n in range(32,-1,-1):
        v=Q(1,2*n+1)-v*x*x
    e=Q(1,67*2**67)
    return x*v+I(-e,e)

PI=16*atan_small(Q(1,5))-4*atan_small(Q(1,239))
P=PI/3

def trig(x,odd):
    from math import factorial
    x=asI(x)
    assert abs(x).hi<=Q(3,2)
    t=I(0)
    for n in range(16,-1,-1):
        t=Q(1,factorial(2*n+odd))-x*x*t
    e=Q(3,2)**(34+odd)/factorial(34+odd)
    return (x*t if odd else t)+I(-e,e)

def g(x,c):
    y=trig(x/2,1)/(c*trig(x/2,0))
    if y.hi<=Q(1,2):
        return atan_small(y)
    return PI/4+atan_small((y-1)/(y+1))

def gp(x,c):
    s,b=trig(x/2,1),trig(x/2,0)
    return c/(2*(c*c*b*b+s*s))

def f(x,c):
    return 2*g(x,c)-x

def maxarea(c):
    m=3*f(P,c)
    q=(1-c)/(1+c)
    assert m>0 and m*m*(1-q*q)>16*q*q
    return m

def basic(n,c):
    assert (2*n-4)*maxarea(c)<4*PI
    print('lower:',n,'directions fail at cosine',c)

def seventeen():
    c,h=Q('0.8543'),Q('0.91')
    m=maxarea(c)
    low=4*PI-29*m
    assert low>Q('0.262') and maxarea(h)<low
    assert gp(I('1.2'),h)>Q(1,2)
    assert 2*f((PI+I('0.5'))/2,c)-f(I('0.5'),h)<low
    assert 2*f((PI+I('1.2'))/2,c)<low
    a=Q('1.9')
    for b,u in [(Q(2),I('0.9325')),(Q('1.8'),I('1.175'))]:
        v=PI-2*u
        for t in [u,v]:
            assert g(t,c)-gp(t,c)*t>0
            assert g(t,c)-gp(t,c)*(t+Q(1,2))+g(I('0.5'),h)>0
        err=2*a*(g(u,c)-g(P,c))+b*(g(v,c)-g(P,c))
        err+=abs(a*gp(u,c)-b*gp(v,c))*2*PI
        assert err<Q('0.0075')
    d=g(P,c)/5-Q('0.0075')
    assert 6*d-PI/5>Q('0.039') and d>Q('0.039')
    assert 30*m-4*PI<Q('0.162')
    assert 5*39>162
    print('lower: 17 directions fail at cosine',c,'by weighted angle deficit')

def run():
    for n,c in [(8,'0.6673'),(10,'0.7395'),(18,'0.8570')]:
        assert len(BOOKS[n])==n
        cover(BOOKS[n],Q(c))
    basic(7,Q('0.6413'))
    basic(9,Q('0.725'))
    seventeen()
    for n,c in [(8,'0.6881'),(16,'0.8469'),(32,'0.924')]:
        basic(n,Q(c))
    for b,q,r,a in [('0.857','0.516','0.003','0.855'),
                    ('0.7395','0.674','0.0078','0.734'),
                    ('0.6673','0.745','0.03125','0.643')]:
        b,q,r,a=map(Q,(b,q,r,a))
        assert b*b+q*q>=1 and b*(1-r*r/2)-q*r>a
    print('PASS covering bounds and angular noise margins')

if __name__=='__main__':
    run()
