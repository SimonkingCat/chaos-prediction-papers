"""Kraft and weighted spherical polygon screen for R84. Python stdlib only."""
import sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Run without -O")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "direction"))
try:
    from cap import BAD, limits
    from bits import PI, g
finally:
    sys.path.pop(0)

DEPTHS = range(1, 6)
CASES = ('0.00095496179', '0.0009577', '0.00095827')


def counts(d=1, left=32):
    """Positive codeword depths. Include strict Kraft inequalities too."""
    if d == 6:
        yield ()
        return
    w = 2**(5-d)
    for n in range(1+left//w):
        for rest in counts(d+1, left-n*w):
            yield (n,)+rest


def regular(k,c):
    # g(x,h) = atan(tan(x/2)/h), so the reciprocal is intentional.
    return 2*PI-2*k*g(2*PI/k, 1/c)


def tables(ell):
    assert limits(BAD, 8, 6*ell) is None
    bounds = [limits(BAD, 8, d*ell) for d in DEPTHS]
    assert all(0 < a < b < 1 for a,b in bounds)
    tab = {}
    for d,(a,b) in enumerate(bounds,1):
        for k in range(3,32):
            lo,hi = regular(k,b).lo, regular(k,a).hi
            assert 0 < lo < hi
            tab[d,k] = (lo,hi)
        for side in (0,1):
            inc = [tab[d,k+1][side]-tab[d,k][side] for k in range(3,31)]
            assert inc[-1] > 0 and all(x>y for x,y in zip(inc,inc[1:]))
    return tab,bounds


def maximize(count,tab,side):
    """Maximize sum of endpoint values over the integer degree relaxation."""
    n=sum(count)
    assert 4<=n<=32
    degrees=[(d,3) for d,m in zip(DEPTHS,count) for _ in range(m)]
    def gain(p):
        d,k=p
        return tab[d,k+1][side]-tab[d,k][side]
    for _ in range(3*n-12):
        p=max((p for p in set(degrees) if p[1]<n-1),key=gain)
        degrees[degrees.index(p)]=(p[0],p[1]+1)
    assert sum(k for d,k in degrees)==6*n-12
    excess=sum(tab[p][side] for p in degrees)-4*(PI.hi if side==0 else PI.lo)
    return excess,Counter(degrees)


def decimal(x,up=False):
    # Round away from the interval, including for negative rational numbers.
    scale=10**10
    t=-((-x*scale)//1) if up else (x*scale)//1
    return ('-' if t<0 else '')+str(abs(t)//scale)+'.'+str(abs(t)%scale).zfill(10)


def screen(v):
    ell=Q(v)
    tab,bounds=tables(ell)
    rows={}
    for count in counts():
        if sum(count)<4:
            continue
        lo,_=maximize(count,tab,0)
        hi,deg=maximize(count,tab,1)
        assert lo<=hi and (hi<0 or lo>0)
        rows[count]=(lo,hi,deg)
    best=max(rows,key=lambda n:rows[n][0])
    lo,hi,deg=rows[best]
    runner=max(x[1] for n,x in rows.items() if n!=best)
    assert lo>runner
    n=sum(best)
    # Certify uniqueness of the multiset for the true optimum of this relaxation.
    taken={(d,k-1):tab[d,k][0]-tab[d,k-1][1] for d,k in deg if k>3}
    left={(d,k):tab[d,k+1][1]-tab[d,k][0] for d,k in deg if k<n-1}
    assert all(a==b or taken[a]>left[b] for a in taken for b in left)
    live=sorted(n for n,x in rows.items() if x[1]>=0)
    assert len(rows)==1776
    print('ell',v,'profiles',len(rows))
    print('cosines', ' '.join('('+decimal(a)+','+decimal(b,True)+')' for a,b in bounds))
    print('best counts',best,'degrees',sorted(deg.items()))
    print('best excess',decimal(lo),decimal(hi,True),'runner upper',decimal(runner,True))
    print('surviving (n4,n5)',[n[3:] for n in live])
    assert all(n[:3]==(0,0,0) and 2*n[3]+n[4]==32 for n in live)
    mixed=max((n for n in rows if n[3] and n[4]),key=lambda n:rows[n][0])
    x,y,z=rows[mixed]
    assert x>max(r[1] for n,r in rows.items() if n[3] and n[4] and n!=mixed)
    print('best mixed',mixed,'excess',decimal(x),decimal(y,True),'degrees',sorted(z.items()))
    return best,live,rows


def run():
    for v,ms,b in zip(CASES,(range(13),range(4,11),()),(0,7,7)):
        best,live,rows=screen(v)
        assert best==(0,0,0,b,32-2*b)
        assert live==[(0,0,0,m,32-2*m) for m in ms]
    assert rows[best][1]<-Q('0.000041')
    print('PASS Kraft, spherical polygon bounds and all degree profiles')

if __name__=='__main__':
    run()
