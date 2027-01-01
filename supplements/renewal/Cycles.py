"""Weighted return counts and expected label changes for the R89 lag controller."""
from collections import Counter
from fractions import Fraction
from functools import cache
if __package__:
    from .Shock import PRE, START, F, A, B, _masks
else:
    from Shock import PRE, START, F, A, B, _masks


def graph(masks):
    return {v:Counter(F[v&~d] for d in masks) for v in PRE}


def profile(rows):
    return [rows[v][v] for v in (0,478,479,511)]+[rows[A][B],rows[B][A]]


def det(rows,t,u):
    """Fraction-free elimination on all 152 physical image states."""
    n=len(PRE)
    m=[[int(i==j)-t*rows[i][j]*(u if i//128!=j//128 else 1)
        for j in PRE] for i in PRE]
    den=sign=1
    for k in range(n-1):
        if not m[k][k]:
            j=next((i for i in range(k+1,n) if m[i][k]),None)
            if j is None:
                return 0
            m[k],m[j]=m[j],m[k]
            sign=-sign
        row=m[k]
        for i in range(k+1,n):
            a=m[i]
            y=a[k]
            for j in range(k+1,n):
                a[j],rem=divmod(a[j]*row[k]-y*row[j],den)
                assert rem==0
        den=row[k]
    return sign*m[-1][-1]


def uniform(masks):
    """I.i.d. uniform masks from epoch one. Use ordinary lag labels everywhere."""
    D=_masks(masks)
    if len(D)==1:
        raise ValueError("need at least one nonzero mask for this finite expectation")
    rows=graph(D)
    n=len(D)
    @cache
    def E(v):
        if v in (A,B):
            return pair()[int(v==B)]
        p=rows[v][v]
        if p==n:
            return Fraction(0)
        return sum(c*(int(v//128!=z//128)+E(z)) for z,c in rows[v].items()
                   if z!=v)/(n-p)
    @cache
    def pair():
        # E_A = r_A + q_A E_B and conversely. A and B never return after exit.
        def part(v,w):
            return sum(Fraction(c,n)*(int(v//128!=z//128)+(E(z) if z!=w else 0))
                       for z,c in rows[v].items()), Fraction(rows[v][w],n)
        a,q=part(A,B)
        b,r=part(B,A)
        return (a+q*b)/(1-q*r),(b+r*a)/(1-q*r)
    for v in PRE:
        assert E(v)==sum(c*(int(v//128!=z//128)+E(z)) for z,c in rows[v].items())/n
    vals={511-x:int(x//128!=F[x]//128)+E(F[x]) for x in START}
    maxval=max(vals.values())
    assert maxval<=14+Fraction(2*n,n-1)
    return dict(masks=list(D),loop_counts=profile(rows),maximum=str(maxval),
                attaining=[v for v in vals if vals[v]==maxval],
                average=str(sum(vals.values())/len(vals)))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    for masks in [[0],[0,5],[0,1,2,4,8,16,32,64],list(range(128))]:
        rows=graph(masks)
        *loops,p,q=profile(rows)
        for t,u in ((-1,2),(2,3),(3,-2)):
            expected=1-t*t*u*u*p*q
            for c in loops:
                expected*=1-c*t
            assert det(rows,t,u)==expected
    print("PASS 12 exact determinants on 152 image states")
    for d in range(1,128):
        uniform([d])
    for D in [[1<<i for i in range(7)],list(range(128))]:
        r=uniform(D)
        print("PASS uniform lag controller",len(r["masks"]),"masks, maximum",
              r["maximum"],"mean",r["average"])


if __name__=="__main__":
    main()
