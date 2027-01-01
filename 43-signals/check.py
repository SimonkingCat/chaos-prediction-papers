"""Directed tests of smooth thresholds, label counts and observation margins."""
from itertools import combinations
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

G = 10**15
P = 10**24
BASE = 10000
DEN = P**4
# The factor exp(v), 0<=v<=4, is rounded down by <100/P.
assert 81*P*4**53 < factorial(53)
assert 2*G*400*81 < P


def exact(s):
    if isinstance(s,float):
        raise ValueError('use decimal strings')
    z=Q(s)*G
    assert z.denominator==1
    return z.numerator


def ceil(a,b):
    return -((-a)//b)


@lru_cache(None)
def factor(digit,place):
    v = digit*place
    assert 0<=v<=4*G
    a=P
    for i in range(52,0,-1):
        a=P+v*a//(i*G)
    return a


@lru_cache(262144)
def floor_proxy(x):
    """Lower bound on G*tanh(x/G), x>=0. Add 2 for the upper bound."""
    assert 0<=x<=2*G
    v,c=divmod(2*x,BASE)
    v,b=divmod(v,BASE)
    d,a=divmod(v,BASE)
    e=factor(c,1)*factor(b,BASE)*factor(a,BASE**2)*factor(d,BASE**3)
    return G*(e-DEN)//(e+DEN)


def dn(x):
    return floor_proxy(x) if x>=0 else -floor_proxy(-x)-2


def up(x):
    return -dn(-x)



from typing import NamedTuple

S = 10**56
DEGREE = 92


class Wide(NamedTuple):
    lo: int
    hi: int


def ceildiv(x, y):
    return -((-x)//y)


def enc(q):
    if isinstance(q,float):
        raise TypeError('enter a rational or a decimal string')
    f = Q(q)*S
    return Wide(f.numerator//f.denominator, ceildiv(f.numerator,f.denominator))


def fine(q):
    i = enc(q)
    if i.lo != i.hi:
        raise ValueError('off grid')
    return i.lo


def neg(x):
    return Wide(-x.hi,-x.lo)


@lru_cache(65536)
def response(t):
    """Bound tanh(t/(2*S)) = (exp(t/S)-1)/(exp(t/S)+1), scaled by S."""
    if t < 0:
        return neg(response(-t))
    if t > 4*S:
        raise ValueError('Taylor range')
    a = b = low = high = S
    for k in range(1,DEGREE+1):
        d = S*k
        a = a*t//d
        b = ceildiv(b*t,d)
        low += a
        high += b
        if b <= 1 and k >= 8:  # next ratio <=4/(k+1)<1/2
            break
    # Every term after k+1 is at most half the preceding one.
    high += 2*ceildiv(b*t,S*(k+1))
    return Wide(S*(low-S)//(low+S), ceildiv(S*(high-S), high+S))



W=(25,22,18,14,10,7,4)         # /100
J=(120,165,145,190,135,175,125)  # /100
H=(5,8,4,3,11,10,6)            # /1000
C=(8,10,3,1,4,2,1)
I=tuple(range(7))
MENU=tuple(a for n in (1,2) for a in combinations(I,n))
PRICE={a:sum(C[i] for i in a) for a in MENU}
R=exact('.02')
FLOOR=exact('.836')
TOP=exact('.846')
BMAX=126
TOL=exact('.00044')
TAU=exact('.000001')


class Box(NamedTuple):
    lo:int
    hi:int


def label(a):
    return ''.join(str(i+1) for i in a)


@lru_cache(None)
def point(x,i,positive,check):
    z=J[i]*x+(1 if positive else -1)*H[i]*(G//10)
    lo,hi=dn(z//100),up(ceil(z,100))
    if check:
        v=response(2*z*(S//G)//100)
        assert lo*(S//G)<=v.lo<=v.hi<=hi*(S//G)
    return Box(lo,hi)


@lru_cache(None)
def gains(x,above,check):
    low=[W[i]*point(x,i,False,check)[above] for i in I]
    return sum(low),tuple(W[i]*point(x,i,True,check)[above]-low[i] for i in I)


def step(x,a,above,check=True):
    raw,g=gains(x,above,check)
    raw+=sum(g[i] for i in a)
    return ceil(raw,100) if above else raw//100


def advance(x,a=()):
    return Box(step(x.lo,a,False),step(x.hi,a,True))


def table():
    # 0 = free threshold, -1 = capacity threshold, positive = total budget.
    b={}
    for k in [0,-1]+list(range(1,BMAX+1)):
        acts=[()] if k==0 else [a for a in MENU if k<0 or PRICE[a]<=k]
        def score(x,above,check=False):
            return max(step(x,a,above,check)-(x if k<=0 else b[k-PRICE[a]][not above])
                       for a in acts)
        # Locate candidate endpoints, then check with both directed engines.
        def edge(above):
            l,u=-R,R
            while u-l>1:
                mid=(l+u)//2
                if score(mid,above)<=0:
                    l=mid
                else:
                    u=mid
            return l if above else u
        lo,hi=edge(True),edge(False)
        assert -R<lo<hi<R and hi-lo<100
        assert score(lo,True,True)<1 and score(hi,False,True)>0
        b[k]=Box(lo,hi)
    assert all(b[j].hi<b[j-1].lo for j in range(1,BMAX+1))
    return b


def decide(x,y):
    if x.lo>y.hi:
        return True
    if x.hi<=y.lo:
        return False
    raise ArithmeticError('precision insufficient')


def cost(x,b):
    if not decide(x,b[-1]):
        return None
    for k in range(BMAX+1):
        if decide(x,b[k]):
            return k
    raise ArithmeticError('increase budget bound')


def starters(x,k,b):
    if not k:
        return ()
    return tuple(a for a in MENU if PRICE[a]<=k and decide(advance(x,a),b[k-PRICE[a]]))


def forward_limit(x,k,alpha):
    """Independent upper DP for all smaller budgets on the reference network.
    Works entirely at 10^56, with its own direct response evaluation.
    """
    if not k:
        return
    scale=S//G
    best=[x*scale]
    @lru_cache(None)
    def replies(y):
        return tuple(tuple(response(ceil(2*J[i]*y,100)+sgn*2*H[i]*(S//1000)).hi
                           for sgn in (-1,1)) for i in I)
    for j in range(1,k):
        top=best[-1]
        for a in MENU:
            if PRICE[a]<=j:
                u=replies(best[j-PRICE[a]])
                top=max(top,ceil(sum(W[i]*u[i][i in a] for i in I),100))
        best.append(top)
    assert max(best)<=alpha*scale


def run(initial,b,delta):
    x=Box(initial-delta,initial+delta)
    row=[]
    for _ in range(32):
        k=cost(x,b)
        if k is None:
            return row,x
        starts=starters(x,k,b)
        forward_limit(x.hi,k,b[0].lo)
        # Replay the lexicographically first least-cost schedule from the lower side.
        y=x.lo
        path=[]
        left=k
        while left:
            a=next(a for a in MENU if PRICE[a]<=left and step(y,a,False)>b[left-PRICE[a]].hi)
            path.append(label(a))
            left-=PRICE[a]
            y=step(y,a,False)
        assert y>b[0].hi and (not path or path[0] in map(label,starts))
        row.append((k,tuple(map(label,starts)),tuple(path)))
        if not k:
            return row,None
        x=advance(x)
    raise ArithmeticError('no deadline witnessed')


def terminal():
    assert sum(W)==100
    assert Q(sum(j*w for j,w in zip(J,W)),10000)*(1-Q('.05')**2)>Q('1.49')
    assert max(J)*Q('.020002')/100+Q(max(H),1000)<Q('.05')
    assert Q('1.9')*Q('.1') < Q('.49')*Q('.5')
    err=ceil(2*TAU*max(J),100)
    # The free map below is concave on [.02,.836]. Upper endpoint is globally absorbing.
    assert min(J)*R//100>max(H)*(G//1000)
    assert step(R,(),False)-err>R
    assert step(FLOOR,(),False)-err>FLOOR
    assert step(TOP,I,True)+err<TOP
    x=R
    y=G
    for n in range(64):
        if x>=FLOOR and y<=TOP:
            return n
        x=step(x,(),False)-err
        y=step(y,I,True)+err
    raise ArithmeticError('no terminal enclosure')


def inputs():
    return tuple(exact('.014')-w*exact('.016')//100 for w in (*W,0))


def probes(values):
    # Known adverse calibration update, then one noisy local read.
    # Physical row distortion acts before the pointwise nonlinear response.
    spread=exact('.016')
    bias=ceil(spread*TAU,G)
    def interval(x,i):
        return Box(point(x-bias,i,False,True).lo-TOL,
                   point(x+bias,i,False,True).hi+TOL)
    good=[]
    for i in I:
        z=[interval(x,i) for x in values]
        if all(p.hi<q.lo for p,q in zip(z,z[1:])):
            good.append(i+1)
        else:
            # Necessity uses the exact common-row member of the admissible family.
            assert point(values[5],i,False,True).hi-point(values[4],i,False,True).lo<2*TOL
        # When the calibration input is uncontrolled the noiseless intervals overlap.
        assert point(values[5],i,False,True).hi<point(values[4],i,True,True).lo
    assert good==[4]
    return min(interval(y,3).lo-interval(x,3).hi for x,y in zip(values,values[1:]))


def free_forecast(x,i):
    """Guaranteed date for a fixed signed mean forecast under constant stress.
    The common-row subclass excludes every earlier date.
    """
    y=Box(x,x)
    z=Box(x,x)
    spread=exact('.1')
    signed=1 if i>=5 else -1
    for t in range(64):
        if min(signed*p for p in y)>=FLOOR:
            assert max(signed*p for p in y)<=TOP
            return t
        assert max(signed*p for p in z)<FLOOR
        z=advance(z)
        err=ceil(spread*TAU*max(J),100*G)
        spread=exact('.1') if max(abs(y.lo),abs(y.hi))<=R else 2*G
        lo,hi=advance(y)
        y=Box(lo-err,hi+err)
    raise ArithmeticError('no signed target band')


def check_robust():
    if not __debug__:
        raise RuntimeError('run with assertions')
    terminal_steps=terminal()
    b=table()
    print('thresholds /',G,'free',b[0],'capacity',b[-1],'terminal steps',terminal_steps)
    xs=inputs()
    print('noisy probe 4 minimum gap /',G,probes(xs))
    times=[free_forecast(x,i) for i,x in enumerate(xs)]
    assert times==[19,20,21,22,29,25,23,22]
    print('PASS no-action signed onset dates',times)
    for i,x in enumerate(xs):
        # TV <= 10^-8, including equality and arbitrary unequal rows.
        row,_=run(x,b,TAU//200)
        # For TV <= 10^-6 check initial cost, initial actions and capacity deadline.
        Y=Box(x-TAU//2,x+TAU//2)
        k=cost(Y,b)
        assert k==row[0][0]==(6,5,3,2,1,0,0,0)[i]
        assert tuple(map(label,starters(Y,k,b)))==row[0][1]
        if k:
            for _ in row:
                assert -R<Y.lo<=Y.hi<R and decide(Y,b[-1])
                Y=advance(Y)
            assert not decide(Y,b[-1])
            if i==0:
                assert 0<Y.lo<=Y.hi<R and advance(Y).hi<0
                assert [p[0] for p in row]==[6,11,20,41]
                assert row[0][2]==('46','46')
        dates=[t for t,entry in enumerate(row) if entry[0]<=10]
        assert (len(row) if k else None)==(4,5,6,8,14,None,None,None)[i]
        assert (max(dates) if k else None)==(0,1,2,4,10,None,None,None)[i]
        print('shock',(i+1)%8,'costs',[z[0] for z in row], 'first paid choices',row[0][1],
              'plan',row[0][2],'first loss',len(row) if k else None)
    print('PASS all budget boundaries and trajectories, independent forward DP')



N=100_000_000
U=S//G


@lru_cache(None)
def wait_inverse(target):
    """First localize by any approximation, then prove by monotone endpoints."""
    a,b=-R,R
    while b-a>1:
        m=(a+b)//2
        if step(m,(),False,False)<=(target.lo+target.hi)//2:
            a=m
        else:
            b=m
    z=Box(a-10,b+10)
    assert step(z.lo,(),True)<=target.lo<target.hi<step(z.hi,(),False)
    return z


def partitions(b):
    cuts=[(b[0],0,0)]
    for k in [-1]+list(range(1,127)):
        x=b[k]
        for t in range(15):
            if t:
                x=wait_inverse(x)
            cuts.append((x,k,t))
    cuts.sort()
    for cap,wait,count in [(10,0,14),(126,0,130),(10,14,168),(126,14,1908)]:
        c=[row for row in cuts if row[1]<=cap and row[2]<=wait]
        assert c[-1][0]==b[0] and len(c)+2==count
        gap=min(y[0].lo-x[0].hi for x,y in zip(c,c[1:]))
        assert gap>0 and c[0][0].lo>-R and c[-1][0].hi<R
        print('PASS budget/time',cap,wait,'cuts',len(c),'labels',count,
              'bits',(count-1).bit_length(),'min gap >=',gap,'/ 10^15')
    return cuts


def answer(cuts,x):
    """Rank of the natural threshold comparisons for an enclosed mean.
    Return None on numerical uncertainty. The neutral equality requires separate
    exact input and is not assumed identifiable from finite-precision samples.
    """
    if any(not (x.hi<=v.lo or x.lo>v.hi) for v,_,_ in cuts):
        return None
    if x.hi>=cuts[-1][0].lo and x.lo<=cuts[-1][0].hi:
        return None
    return sum(x.lo>v.hi for v,_,_ in cuts)+(x.lo>cuts[-1][0].hi)


def decode(cuts,rank):
    """Decode an exact rank for one of the verified disjoint-cut tables."""
    if rank is None:
        return None
    assert 0<=rank<=len(cuts)+1
    cap=max(k for _,k,_ in cuts)
    horizon=max(t for _,_,t in cuts)
    if rank >= len(cuts):
        # Equality at the free fixed point is neutral. One paid action is necessary.
        return ('neutral',None,[1]*(horizon+1)) if rank == len(cuts) else ('positive',None,[0]*(horizon+1))
    costs=[None]*(horizon+1)
    for _,k,t in cuts[:rank]:
        if k:
            costs[t]=min(costs[t] or cap+1,k if k>0 else cap+1)
    return 'negative',next((i for i,v in enumerate(costs) if v is None),None),costs


def local(z,i,hi,act=False):
    num=z*J[i]
    arg=(ceildiv(num,50) if hi else num//50)+(1 if act else -1)*H[i]*(S//500)
    return response(arg)[hi]


def mean(v,hi):
    raw=sum(w*y for w,y in zip(W,v))
    return ceildiv(raw,100) if hi else raw//100


def calibration(cuts):
    xs=inputs()
    codes=[answer(cuts,Box(x,x)) for x in xs]
    assert all(x is not None for x in codes)
    assert len(set(codes))==6 and codes[5:]==[codes[5]]*3
    profiles=[decode(cuts,k) for k in range(len(cuts)+2)]
    assert len({(s,d,tuple(c)) for s,d,c in profiles})==len(cuts)+2
    assert [profiles[i][1] for i in codes]==[4,5,6,8,14,None,None,None]
    assert [profiles[i][2][0] for i in codes]==[6,5,3,2,1,0,0,0]
    y=[[Box(local(m*U,i,False),local(m*U,i,True)) for m in xs] for i in range(7)]
    # Independent absolute errors. The closest differently labelled pair
    # for each installation determines its exact noise threshold.
    for identify in (False,True):
        pairs=[(a,b) for a,b in combinations(range(8),2) if identify or codes[a]!=codes[b]]
        def gap(mask,a,b):
            lo=max(y[i][b].lo-y[i][a].hi for i in range(7) if mask>>i&1)
            hi=max(y[i][b].hi-y[i][a].lo for i in range(7) if mask>>i&1)
            return Box(lo,hi)
        bounds=[]
        for mask in range(1,128):
            distances=[gap(mask,a,b) for a,b in pairs]
            bounds.append(Box(min(x.lo for x in distances),min(x.hi for x in distances)))
        winner=(5,6) if identify else (4,5)
        probe=gap(8,*winner)
        assert all(gap(8,a,b).lo>probe.hi for a,b in pairs if (a,b)!=winner)
        assert gap(127-8,*winner).hi<probe.lo
        assert probe==bounds[7]
        assert all(z==probe for mask,z in enumerate(bounds,1) if mask&8)
        assert all(z.hi<probe.lo for mask,z in enumerate(bounds,1) if not mask&8)
        assert bounds[7].lo>2*TOL*U
        print('PASS',('identify' if identify else 'joint'),'critical absolute error x 10^18 in',
              (probe.lo//(2*10**38),ceildiv(probe.hi,2*10**38)),'probe 4 matches all seven')
    print('PASS 8 hypotheses give six joint codes',codes)


def propagate(v,hi,action=()):
    """Only row 1 is shifted by (+10^-8,-10^-8,0,...).
    Evaluate each endpoint as a whole vector. The physical rows are nonnegative.
    """
    raw=sum(w*y for w,y in zip(W,v))*(N//100)
    tilted=raw+v[0]-v[1]
    m=ceildiv(raw,N) if hi else raw//N
    q=ceildiv(tilted,N) if hi else tilted//N
    return tuple(local(q if i==0 else m,i,hi,i in action) for i in range(7))


def rank_two(b):
    base=fine('.012443937459325')
    eta=S//(2*N)
    assert base<fine('.02') and b[0].lo>exact('.012')
    assert b[0].hi<exact('.013')
    for same_probe in (False,True):
        first=[]
        for sign in (-1,1):
            c=base-int(same_probe)*sign*fine('.00000000094')
            v=(c+sign*fine('.044'),c-sign*fine('.05'))+(c,)*5
            assert max(v)-min(v)==fine('.094') and mean(v,False)==mean(v,True)==c
            q=c+(v[0]-v[1])//N
            assert q==base if same_probe else c==base
            first.append(propagate(v,False))
            # One admissible payment, even for the worst path, already suffices.
            assert mean(propagate(v,False,(3,)),False)>b[0].hi*U+eta
            lo=hi=v
            loss=None
            for t in range(80):
                m,z=mean(lo,False),mean(hi,True)
                assert m<=z
                if loss is None:
                    if z+eta<b[-1].lo*U:
                        loss=t
                    else:
                        assert m-eta>b[-1].hi*U
                if m>=R*U or z<=-R*U:
                    direction=1 if m>0 else -1
                    assert direction==sign*(1-2*int(same_probe))
                    assert t=={(False,-1):47,(False,1):44,(True,-1):40,(True,1):44}[same_probe,sign]
                    assert loss==(None if direction==1 else (42 if same_probe else 45))
                    print('PASS matched',('row1' if same_probe else 'mean'),'sign',sign,
                          'center exit',direction,'at',t,'loss',loss,'cost',int(direction<0))
                    break
                assert -R*U<m<=z<R*U and max(hi)-min(lo)<=S//10
                lo,hi=propagate(lo,False),propagate(hi,True)
            else:
                raise ArithmeticError('trap not reached')
        assert [i+1 for i,(x,y) in enumerate(zip(*first)) if x==y]==(
            [1] if same_probe else [2,3,4,5,6,7])


def verify():
    if not __debug__:
        raise SystemExit('requires assertions')
    terminal()
    b=table()
    cuts=partitions(b)
    calibration(cuts)
    rank_two(b)


if __name__=='__main__':
    check_robust()
    verify()
