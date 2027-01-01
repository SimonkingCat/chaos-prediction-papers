"""A common angular upper bound for m=2..10 at latency 0.00095768."""
from fractions import Fraction as Q
from pathlib import Path
import sys

import faces85 as face
from degrees85 import cat, vertex

if not __debug__:
    raise RuntimeError("Run without -O")

LAM = [0,0,17800,29000,29000,67700,61100,81700,81300]
FEES = [7002822,7514165,7514165,7002822,7180882,7358943,5279210,4970249,
        4661287,3862467,3862467,3862467,11780231,11780231,11780231,
        6709153,6709153,6709153,7175481,7403187,7394536,5304022,
        5258855,5304022,5381146,5381146,5381146]
CREDIT = (7377897,48773939)
SLOPE = 5669691
V = (199093533307,285358813012)
P = 697695407425


def bounds():
    face.check_radii()
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'direction'))
    try:
        from cap import margin, BAD
    finally:
        sys.path.pop(0)

    ell = Q('0.00095768')
    s, l = Q('0.9237461'), Q('0.8494037')
    for d, c in [(4,l), (5,s)]:
        assert margin(BAD,8,d*ell,c)[1] < 0
    U, W = (1-s)/(1+s), (1-l)/(1+l)
    assert U < Q(V[0],face.F)**2 and W < Q(V[1],face.F)**2
    assert U/W < Q(P,face.F)**2
    # The sole radius-dependent cached table uses a key without the radii.
    saved = face.V, face.P
    face.bound.cache_clear()
    try:
        face.V, face.P = V, P
        return face.table([(int(i>=4),v) for i,v in enumerate(LAM)])
    finally:
        face.V, face.P = saved
        face.bound.cache_clear()


def main():
    hi = bounds()
    assert face.F == 10**12
    for f, v in hi.items():
        b = sum(i>=4 for i in f)
        total = sum(FEES[3*i+b-int(i>=4)] for i in f)
        assert v <= (total-1900)*10000, (f,v,total)
    for u in (0,1):
        for d in range(3,30):
            cost = vertex((LAM,FEES),u,d)
            assert cost <= (CREDIT[u]+SLOPE*d+25)*10000, (u,d,cost)
    print('PASS 165 face bounds and all stellar charges')
    for m in range(2,11):
        cost = CREDIT[0]*(32-2*m)+CREDIT[1]*m+SLOPE*(180-6*m)
        total = cost+25*(32-m)-1900*(60-2*m)
        gap = 4*(face.TOP-1)-total*10000
        assert gap > 0
        print(m, 'gap greater than', gap//10**6, 'millionths')
    print('PASS no mixed covering at or above 0.00095768')


if __name__=='__main__':
    main()
