"""R92. Cross-check the cap breakpoints and the first label count attaining the envelope."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from pricing.Hard import plan


def envelope(beta):
    """All finite label counts, write rates in [0,1]."""
    t = max(0, 2 * Q(beta) - 1)
    if t > 1:
        raise ValueError("normalize beta to [0,1]")
    return Q(7) - t, (5 if not t else 4 + t.numerator + t.denominator)


@cache
def rows(k):
    """Integer (label count, writes, reads, length) witnesses, without merging."""
    return [(5,0,7,1)] + [
        (4+m+p,m+h,14*m-h-p,2*m)
        for m in range(1,k-3) for h in range(1,m+1)
        for p in range(min(h,k-4-m)+1)
    ]


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    # All discontinuities, endpoints and a point in each intervening interval.
    tests=0
    for k in range(5,26):
        caps=sorted({Q(w,l) for _,w,_,l in rows(k)})
        for beta in caps+[(x+y)/2 for x,y in zip(caps,caps[1:])]:
            tests += 1
            possible=[(Q(r,l),labels) for labels,w,r,l in rows(k)
                      if w*beta.denominator<=l*beta.numerator]
            price,labels=min(possible)
            bound,required=envelope(beta)
            assert price>=bound and (price==bound)==(k>=required)
            assert price!=bound or labels==required
            assert (price<7)==(beta>=Q(k-3,2*(k-4)))
            actual,choice=plan(k,beta)
            assert actual==price
            if choice:
                m,h,p=choice
                assert m+4+p<=k and 0<=h-p<=1
                assert Q(m+h,2*m)<=beta and Q(14*m-h-p,2*m)==price
    print("PASS hard budget, K=5..25,",tests,"threshold and interior checks")
    for beta in ["1/2","3/5","2/3","7/10","3/4","1"]:
        read,labels=envelope(beta)
        print("cap",beta,"best reads",read,"first K",labels)


if __name__=="__main__":
    check()
