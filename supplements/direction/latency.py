"""Fixed-length direction messages. All critical tests on exact rational bounds."""
from cap import BAD,CENTER,GOOD,Q,T,limits,margin
from bits import cover,basic
from itertools import product

def book32():
    # Integer approximations to normalized icosahedron and dual, scaled inward.
    cube=list(product((-5773502,5773502),repeat=3))
    for x,y in product((-1,1),repeat=2):
        for p in ((0,5257311*x,8506507*y),(0,9341723*x,3568220*y)):
            cube.extend(p[k:]+p[:k] for k in range(3))
    return cube

def check(j,t,a,b):
    l,h=limits(BAD,j,t)
    assert Q(a)<l<h<Q(b),(j,t,l,h)
    print('j',j,'time',t,'cosine between',a,b)

def audit():
    for j,a,b in [(6,'0.8546004','0.8546010'),(7,'0.7333581','0.7333587'),
                  (8,'0.6422200','0.6422210')]:
        check(j,0,a,b)
    assert limits(BAD,5,0) is None
    assert limits(GOOD,8,0)[1]<Q(1,3)
    print('PASS regular tetrahedron witness for the four-scenario bound')
    for delay,entries in [
      (Q('0.00053'),[(8,3,'0.714','0.715'),(8,4,'0.742','0.743'),
                     (7,4,'0.847','0.848'),(7,5,'0.882','0.883')]),
      (Q('0.0009549'),[(8,3,'0.785','0.790'),(8,4,'0.848','0.850'),
                       (8,5,'0.92257','0.92259')]),
      (Q('0.0009582'),[(8,5,'0.92396','0.92398')])]:
        for j,b,a,c in entries:check(j,b*delay,a,c)
    assert limits(BAD,6,5*Q('0.00053')) is None
    assert limits(BAD,8,6*Q('0.0009549')) is None
    basic(32,Q('0.92396'))
    # 12 icosahedron vertices are part of book32; 32 vertices have triangular facets.
    cover(book32()[8:11]+book32()[14:17]+book32()[20:23]+book32()[26:29],Q('0.794'))
    cover(book32(),Q('0.92259'))
    print('PASS fixed-width bits for latency .00053: no solution / 5 / 4')
    from upper32 import optimum
    support=optimum()
    lo,hi=Q('0.00095496179'),Q('0.00095496196')
    assert Q('0.0009549')<lo<hi<Q('0.0009582')
    assert margin(BAD,8,5*lo,support.lo)[0]>Q(4,10**12)
    assert margin(BAD,8,5*hi,support.hi)[1]<-Q(9,10**12)
    print('PASS best fixed width 5 at the upper limit; per-bit latency in (0.00095496179,0.00095496196)')
if __name__=='__main__':audit()
