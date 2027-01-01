"""R84. Five initial axes, arbitrary rolls. Exact rational acceptance tests.
Python 3.10+, standard library. Reuses the R83 full-roll response certificate.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'direction'))
try:
    from cap import BAD, margin, root, UNIT, T
finally:
    sys.path.pop(0)

# n=(x,sqrt(3)*y,z), using integer tenths for x,y,z.
AXES = [(8,0,6), (8,3,-3), (8,-3,-3), (-5,5,0), (-5,-5,0)]
COS2 = dict(P=Q('0.73'), Q=Q('0.64'), R=Q('0.525'))
# R82 Segments.md adjacent strict ticks at denominator 2^60.
AXIAL = {6:2657709802379838, 7:4850032810084268, 8:6494730910575780}
GRID = 10**10


def pair(i,j):
    x,y,z = AXES[i]
    u,v,w = AXES[j]
    return (1+Q(x*u+3*y*v+z*w,100))/2


def geometry():
    assert all(pair(i,i)==1 for i in range(5))
    assert all(pair(i,j)==COS2['P'] for i,j in combinations(range(3),2))
    assert max(pair(i,j) for i,j in product(range(3),range(3,5)))==COS2['R']
    assert pair(3,4)==Q(1,4)
    assert tuple(map(sum,zip(*AXES[:3])))==(24,0,0)
    assert all(v[0]==8 for v in AXES[:3])
    print('PASS all axes, pair bounds and triple centroid')


def bracket(j,key,lo,hi):
    c = root(COS2[key])
    u = c+Q(1,UNIT)
    l,r = Q(lo,GRID),Q(hi,GRID)
    assert c*c <= COS2[key] < u*u and 0 < l < r < T
    # Lower tick: use a smaller axial cosine; upper tick: use a larger one.
    a = margin(BAD,j,l,c)[0]
    b = margin(BAD,j,r,u)[1]
    assert a > 0 > b, (j,key,a,b)
    print(j,key,'in',lo,hi,'/ 10^10; positive and negative slack at least',
          a*10**15//1,(-b)*10**15//1,'x 10^-15')
    return l,r


def display(name,lo,hi):
    assert lo < hi
    print(name,'in',lo*GRID//1,-((-hi*GRID)//1),'/ 10^10')


def run():
    geometry()
    assert BAD==(-Q(1,2500),-Q(1,100))
    a = {j:(Q(t,2**60),Q(t+1,2**60)) for j,t in AXIAL.items()}
    for j,cc in [(6,COS2['P']), (7,COS2['R']), (8,Q(1,4))]:
        assert margin(BAD,j,0,root(cc)+Q(1,UNIT))[1]<0
    print('PASS P6, R7 and pair (4,5) at grade 8 impossible even now')
    p7 = bracket(7,'P',22267349,22267372)
    q7 = bracket(7,'Q',13089493,13089526)
    p = bracket(8,'P',39002420,39002436)
    q = bracket(8,'Q',30968746,30968768)
    r = bracket(8,'R',17842105,17842143)
    assert q7[1] < a[7][0]/3 and p7[1]/2 < a[7][0]/3
    L,H = a[8]
    assert r[1]<L/3
    assert 0<q[0]<q[1]<p[0]<p[1]<L
    x = 3*p[0]-2*H,3*p[1]-2*L
    y = 2*q[0]-H,2*q[1]-L
    z = (3*q[0]-H)/2,(3*q[1]-L)/2
    assert 0<x[0]<x[1]<y[0]<y[1]<z[0]<z[1]<L
    assert z[1]<2*q[0]-p[1]
    display('8 fixed switch',*x)
    display('8 prefix switch',*y)
    display('8 strict-gain cutoff',*z)
    assert Q('44.433')<100*(L/p[1]-1)<100*(H/p[0]-1)<Q('44.435')
    print('PASS gain at h=0 between 44.433 and 44.435 percent')
    # Radius 0.01 rad. All axes in one patch share the same message.
    radius,ell = Q('0.01'),Q('0.0025')
    direct = 1-radius**2/2
    triple = Q(4,5)*direct-Q(3,5)*radius
    assert direct==Q('0.99995') and triple==Q('0.79396')
    assert max(p[1]/2,H/3)<ell
    for d,c in [(1,triple),(2,direct)]:
        s = margin(BAD,8,d*ell,c)[0]
        assert s>0
        print('patch depth',d,'positive slack at least',s*10**12//1,'x 10^-12')
    print('PASS prefix 0, 10, 11 on five patches; fixed length impossible')

    # Exact limits for the union of five closed caps when h=0.
    assert p[0]/2>Q('0.00195')
    assert margin(BAD,8,Q('0.00195'),root(Q('0.53'))+Q(1,UNIT))[1]<0
    c1 = direct+radius**4/24
    c0 = c1-radius**6/720
    s0 = radius-radius**3/6
    s1 = s0+radius**5/120
    assert 0<c0<c1<1 and 0<s0<s1<radius
    # Prefix: the two deeper leaves cover the full fourth and fifth caps.
    l,u = Q(56322903,GRID),Q(56322910,GRID)
    assert margin(BAD,8,l,c0)[0]>0>margin(BAD,8,u,c1)[1]
    assert margin(BAD,8,u/2,triple)[0]>0
    assert max(p[1]/2,H/3)<l/2
    print('8 caps, prefix in 56322903 56322910 / 20000000000')

    # Fixed: optimal two-command covering of the first three caps.
    # z = cos D, w = cos(D+radius), C = sqrt((1+w)/2).
    eps = Q(1,UNIT)
    z0,z1 = Q('.46')*c0-Q('.72')*s1,Q('.46')*c1-Q('.72')*s0
    assert 0<z0<z1<Q('.46')<c0
    w0 = z0*c0-(root(1-z0*z0)+eps)*s1
    w1 = z1*c1-root(1-z1*z1)*s0
    assert 0<w0<w1<1
    C0,C1 = root((1+w0)/2),root((1+w1)/2)+eps
    assert Q('.84965')<C0<C1<Q('.84966')
    assert C0>Q('.81') and C0*C0>Q('.535')
    a0,a1 = Q(38342789,GRID),Q(38342806,GRID)
    assert margin(BAD,8,a0,C0)[0]>0>margin(BAD,8,a1,C1)[1]
    assert max(H/3,r[1])<a0/2<a1/2<l/2
    print('8 caps, fixed in 38342789 38342806 / 20000000000')
    assert Q('46.8930')<100*(l/a1-1)<100*(u/a0-1)<Q('46.8931')
    print('PASS optimal gain on continuous patches between 46.8930 and 46.8931 percent')


if __name__ == '__main__':
    run()
