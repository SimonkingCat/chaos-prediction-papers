"""One set of sensors shared by two different tasks. Python >=3.10."""
from guard import solve
from snapshot import START,V,split,sites,wait,common,minimal,inf
from cuts import predicted
from functools import cache
from fractions import Fraction as Q
import argparse

@cache
def snapshot(mask,t):
    groups=split(START,mask)
    return (max(common(minimal(wait(g,t)))[0] for g in groups),
            Q(max(predicted(g) for g in groups),2))

def designs(k, t=0, budget=inf, error=inf, capacity=None, rate=inf):
    if not 0<=k<=7 or t<0 or (capacity is not None and not 1<=capacity<=7):
        raise ValueError('invalid size, waiting time or protection capacity')
    if t>=3:return []
    keep=[]
    for m in range(128):
        if m.bit_count()>k:continue
        b,e=snapshot(m,t)
        if b==inf or b>budget or e>error:continue
        r=None
        if capacity is not None:
            r,startup=solve(capacity,m)
            if r=='F' or r>rate:continue
            assert startup==0
        keep.append((b,e,m.bit_count(),sites(m),r))
    return sorted(keep)

def checks():
    assert designs(3,0,18,5)==[]
    assert designs(3,0,22,5)==[(22,5,3,'246',None)]
    for k in range(2,8):
        both=designs(3,0,18,6,k,8)
        assert both==[(18,6,3,'346',8)]
        print('recovery <=18, quote error <=6, rate <=8, capacity',k,both)
    for t in (0,1,2):
        for k in range(8):
            allsets=designs(k,t)
            priced=designs(k,t,capacity=2,rate=8)
            if priced and priced[0][0]==allsets[0][0]:
                print('minimum size for both optima at wait',t,'=',k,
                      [v[3] for v in priced if v[0]==allsets[0][0]])
                break
    import active_frontier as active
    from snapshot import F
    assert tuple(active.F)==F and tuple(active.V)==V and tuple(active.STARTS)==START
    print('PASS two implementations match all 512 physical states and 29 shocks')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--sites',type=int,default=3,help='number installed, 0 through 7')
    p.add_argument('--delay',type=int,default=0,help='updates after initial snapshot')
    p.add_argument('--budget',type=int,default=18)
    p.add_argument('--error',type=Q,default=6,help='max error quoting original cost')
    p.add_argument('--protection',type=int,choices=range(1,8),help='add repeated shock test of 45')
    p.add_argument('--rate',type=Q,default=8)
    args=p.parse_args()
    if args.check:checks()
    else:
        rows=designs(args.sites,args.delay,args.budget,args.error,args.protection,args.rate)
        print('guaranteed fee | quote radius | size | sites | required rate')
        for z in rows:print(' | '.join(str(s) if s is not None else '-' for s in z))
        if not rows:print('infeasible')
