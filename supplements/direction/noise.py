"""R83. Sharp one-bit noise threshold at the exact axial deadline."""
from cap import Q, X, V, CENTER, root, UNIT, margin, limits, T

if not __debug__:
    raise RuntimeError("Enable assertions")

# Strict dyadic brackets from the R82 two-segment certificate.
TICKS = {6:2657709802379838, 7:4850032810084268, 8:6494730910575780}
C = 4*X/5,4*V/5
EPS = Q(1,UNIT)

def bounds(j):
    t0,t1 = [Q(TICKS[j]+k,2**60) for k in (0,1)]
    b0,b1 = limits(CENTER,j,t0)[0],limits(CENTER,j,t1)[1]
    c0,c1 = limits(C,j,t0)[0],limits(C,j,t1)[1]
    a0,a1 = root(1-b1*b1-c1*c1),root(1-b0*b0-c0*c0)+EPS
    R0,R1 = root(1-b1*b1),root(1-b0*b0)+EPS
    assert 0 < Q('0.1') < c0 < c1 < b0 < b1 < Q('0.577') < a0 < a1 < 1
    assert b0*b0 > Q('0.01') / Q('0.99')
    assert Q('0.1') < R0 < R1 < 1
    assert Q('.557')<b0<b1<Q('.55762') and Q('.201')<c0<c1<Q('.20141')
    assert Q('.805')<a0<a1<Q('.806') and Q('.8301')<R0<R1<Q('.831')
    assert (T-t0)*j/64 < Q('.00126')
    return t0,t1,b0,b1,a0,a1,R0,R1,c0,c1

def audit():
    gain = Q('0.99')*(X+T*V)
    assert (8*gain)**2 > 2*(Q('1.009')*T/8)**2
    assert 10*gain>Q('1.009')*T/8*Q('1.3')
    assert Q('1.1')**2*Q('.99')>1
    h=Q('.00126')
    assert Q('.74475074894409')+Q('0.4036')*(X+T*V)+h*Q('.7576')+h*h/Q('1.44')<Q('.746')
    assert Q('.71')**2*Q('.99')>Q('.558')**2
    assert Q('1.1')**2 < (1-Q('.875')**2)*Q('2.3')**2
    assert (1-Q('.875')**2)*(1-Q('.092')**2/2)**2>Q('.48')**2
    assert T/5-3*T*T>Q('.003')*Q('.746')
    assert Q('.557')*(1+10*gain*512/Q('.019'))>1
    r=Q('.4348')-Q('.3953')
    assert r==Q('.0395') and Q('.4348')+Q('.3953')==Q('.8301')
    A,B,C3=map(Q,('.80528','.55762','.20141'))
    assert A*A+B*B+C3*C3<1
    # Endpoints in units of 1e-7 for the radial cutoff and noise radius.
    rows = [
        (6,394295,394298,3953422,3953425),
        (7,394333,394336,3953364,3953367),
        (8,394358,394361,3953326,3953329)
    ]
    # The same pair of directions and the same observation split work for
    # all three grades at the sharp threshold of grade 8.
    _,_,b8,_,a8,_,_,R8,c8,_=bounds(8)
    r8=Q(rows[-1][1],10**7)
    p8=((10*r8-1)*X,(10*r8-1)*V)
    z8=a8*root(1-r8*r8)+b8*r8
    for j,l,h,low,high in rows:
        t0,t1,b0,b1,a0,a1,R0,R1,c0,c1=bounds(j)
        r0,r1,e0,e1=(Q(k,10**7) for k in (l,h,low,high))
        assert 0<r0<r1<Q('0.1')
        p0,p1=(((10*r-1)*X,(10*r-1)*V) for r in (r0,r1))
        # For rejection use the favorable time & projection; reverse for acceptance.
        z0=a1*(root(1-r0*r0)+EPS)+b1*r0
        z1=a0*root(1-r1*r1)+b0*r1
        assert margin(p0,j,t0,z0)[1]<0<margin(p1,j,t1,z1)[0]
        assert e0 < (R0-r1)/2 < (R1-r0)/2 < e1
        if j<8:
            assert b1<b8 and c1<c8 and R8<R0
            assert margin(p8,j,t1,z8)[0]>0
        assert r1<r and b1<B and c1<C3
        assert margin(((10*r-1)*X,(10*r-1)*V),j,t1,A*root(1-r*r)+B*r)[0]>0
        print('j',j,'b, c, U x 10^8 brackets',
              *((int(lo*10**8), -int((-hi*10**8)//1)) for lo,hi in ((b0,b1),(c0,c1),(R0,R1))))
        print('j',j,'r* in',l,h,'rho* in',low,high,'/ 10000000')
    print('PASS rational protocol: split 0.4348, noise 0.3953, normalize (80528,55762,20141)')
    print('PASS common two directions and split at grade 8 noise limit')
    print('PASS sharp one-bit noise brackets at the three exact axial deadlines')

if __name__=='__main__':
    audit()
