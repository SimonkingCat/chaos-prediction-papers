"""R93. Inverse bounds from a non-truncated natural prediction horizon.
Uncertainty can be any nonempty compact subset of the R82 rectangle.
"""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys
if __package__:
    from ..uncertainty import certified_series as cs
else:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"uncertainty"))
    import certified_series as cs

X,V,T,D,E=Q(1,2500),Q(1,100),cs.T,cs.D,cs.EPS
L,U=Q(99,100),Q(1009,1000)
P0=(Q(10961336079,2**40),Q(685083505,2**36))
ROOT={6:2657709802379838,7:4850032810084268,8:6494730910575780}


@cache
def path(pos,vel,j=0):
    assert abs(pos)<=X and abs(vel)<=V and 0<=j<=8
    return cs.coeffs(2500*pos,100*vel,j)[0]


def band(z,t):
    lo,hi=cs.eval_at(z,t)
    return Q(lo,cs.S),Q(hi,cs.S)


def isolate(f,l,h,steps):
    assert f(l)[1]<0<f(h)[0]
    for _ in range(steps):
        x=(l+h)/2
        a,b=f(x)
        if a>0:
            h=x
        elif b<0:
            l=x
        else:
            break
    assert f(l)[1]<0<f(h)[0]
    return l,h


@cache
def boundary():
    def margin(v):
        return tuple(d-D for d in band(path(-X,v,5),T))
    v0,v1=isolate(margin,-Q('0.008218979368'),-Q('0.008218979366'),2)
    top=path(X,V)
    lower,upper=path(-X,v0),path(-X,v1)
    def gap(t):
        a,b=band(top,t)
        return a-band(upper,t)[1]-2*E,b-band(lower,t)[0]-2*E
    h0,h1=isolate(gap,P0[1],Q(3,200),31)
    assert v1<V-Q(12,1000)
    assert h1-h0<Q(1,10**10) and v1-v0<Q(1,10**11)
    return (v0,v1),(h0,h1)


def slope(j):
    assert 6<=j<=8
    return 64*2*U*T*Q(12,1000)/(L*L*j*P0[0])


def deadline(j):
    return Q(ROOT[j],2**60),Q(ROOT[j]+1,2**60)


def interval(a,b):
    return [str(a),str(b)]


def inverse(horizon="1/100",budget=8):
    """Conditional on exact P=horizon at tolerance 1/2000. See Inverse.md."""
    if type(horizon) not in (int,str,Q) or type(budget) is not int or budget not in ROOT:
        raise ValueError("需要有理期限、预算 6、7 或 8")
    try:
        h=Q(horizon)
    except (ValueError,ZeroDivisionError) as e:
        raise ValueError("期限格式有误") from e
    if not P0[1]<=h<T:
        raise ValueError("仅接受已认证的非截断区间 [685083505/68719476736, 1/64)")
    _,(lo,hi)=boundary()
    l,r=deadline(budget)
    last=r+slope(budget)*(h-P0[0])
    assert last<h
    return dict(horizon=str(h),tolerance=str(E),budget=budget,
                immediate_costs=[6] if h<=lo else ([5,6] if h>=hi else None),
                transition_interval=interval(lo,hi),
                deadline_bounds=interval(l,last),minimum_lead=str(h-last))
def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    bottom,top=path(-X,-V),path(X,V)
    assert band(top,P0[0])[1]-band(bottom,P0[0])[0]<2*E
    assert band(top,P0[1])[0]-band(bottom,P0[1])[1]>2*E
    a,b=band(top,T)
    assert b<D
    assert b-2*E*L/U+U*T*4/64<D
    assert 2*E>U*max(2*X,2*V*T)
    assert L*L*T>U*U*Q(3,200)
    assert (2*E/U-2*X)/T>Q(12,1000)
    assert band(path(-X,-V,6),T)[0]>D
    assert 2*X*U<2*E and 2*V*T*U<2*E
    # all coordinate-direction derivatives use the same tube
    rate=(70*T+Q(3,2)/Q(72,100))/(1-35*T*T)
    assert rate<4 and Q(999,1000)-T*rate>Q(9,10)
    assert V+rate*(X+V*T)<Q(12,1000)
    assert 2*X*4<Q(9,10)*Q(12,1000)
    (v0,v1),(lo,hi)=boundary()
    print("negative critical velocity offset, magnitude",cs.out(-v1,-v0))
    print("critical forecast horizon",cs.out(lo,hi))
    for j in ROOT:
        k=slope(j)
        assert k<{6:Q(414,1000),7:Q(355,1000),8:Q(310,1000)}[j]
        l,r=deadline(j)
        print("budget",j,"delay ratio upper",cs.out(k,k,7),
              "sharp full-box lead",cs.out(P0[0]-r,P0[1]-l))
    for h in (Q(1,100),Q(11,1000),Q(3,200)):
        rec=inverse(h,8)
        print("P",h,"possible immediate costs",rec["immediate_costs"],
              "deadline enclosed by",cs.out(*map(Q,rec["deadline_bounds"])))
    print("PASS subset-independent bounds, 4 excluded, 5/6 transition isolated")


if __name__=="__main__":
    check()
