"""A shared edge improves the spherical area screen. Standard library only."""
from area84 import Q, PI, screen, regular
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"direction"))
try:
    from bits import trig, g
finally:
    sys.path.pop(0)
from itertools import product


def run():
    best,live,rows=screen('0.00095824')
    assert live==[best]==[(0,0,0,7,18)]
    assert all(r[1]<-Q('0.00023') for n,r in rows.items() if n!=best)
    assert rows[best][1]<Q('0.001444')
    from cap import BAD,limits
    # Enlarge both types to rational caps at this time.
    b,s=Q('0.8495638'),Q('0.9239823')
    for d,c in [(4,b),(5,s)]:
        assert limits(BAD,8,d*Q('0.00095824'))[0]>c
    area={(c,k):regular(k,c) for c in (b,s) for k in range(3,25)}
    excess=area[b,6]+6*area[b,7]+18*area[s,5]-4*PI
    assert excess<Q('0.0015')
    def gain(c,k):
        return area[c,k+1]-area[c,k]
    cut=gain(b,6)
    assert cut>Q('.003')
    for c,k in product((b,s),range(3,24)):
        if (c,k)==(b,6):
            continue
        if (c==b and k<6) or (c==s and k<5):
            assert gain(c,k)>cut+Q('.003')
        else:
            assert gain(c,k)<cut-Q('.003')
    for c,k in [(b,6),(b,7),(s,5)]:
        assert area[c,k]-PI*(1-c)>Q('.1')

    def div(c,x):
        return x-2*g(x,1/c)
    def slope(c,x):
        a,h=trig(x/2,0),trig(x/2,1)
        return 1-c/(a*a+c*c*h*h)

    u=Q('.246')
    for c,k,z,short in [(b,6,Q('.972'),True),(b,7,Q('.97'),False),
                        (s,5,Q('1.39'),False)]:
        a=2*PI/k
        d=slope(c,a)
        assert d>0
        loss=div(c,a)+d*(z-a)-div(c,z)
        assert loss>Q('.00027')
        si=trig(z/2,1)
        if short:
            assert z<a and slope(c,z)>0 and (1-c*c)*si*si>u*u
        else:
            assert z>a and (1-c*c)*si*si<u*u

    # Hemisphere and endpoint tests in the two long-edge cases.
    assert s>1-2*u*u
    x=Q('.25')
    p=trig(x,0)
    assert p>b and trig(Q('.97'),0)>0 and trig(Q('1.39'),0)>0
    assert 1-b*b>Q('.527')**2
    assert b*p+Q('.527')*trig(x,1)*trig(Q('.97'),0)>1-2*u*u
    assert 1-b<Q('.29')**2*(1+b)
    a=2*PI/7
    d=slope(b,a)
    assert 2*Q('.29')*trig(x/2,1)/trig(x/2,0)<d
    assert div(b,a)-d*a>Q('.02')
    assert 6*Q('.00027')>Q('.0015')
    print('PASS only degree profile B6 + 6 B7 + 18 S5')
    print('PASS enlarged excess < 0.0015, six distinct sector deficits > 0.00162')
    print('PASS no feasible binary prefix code at per-bit latency 0.00095824')

if __name__=='__main__':
    run()
