"""R88. Minimax dynamics and exact refresh intervals (Python >= 3.10).

A state index includes both hidden state and retained memory. A stage
option is a COMPLETE observable policy for that epoch, never one option
per hidden state. Each row lists (next state, cost) edges; empty = invalid.
"""
from functools import cache
from itertools import product
from math import inf, isqrt


def _nat(k):
    if type(k) is not int or k<0:
        raise ValueError("expected a nonnegative integer")
    return k


def _stage(options,n):
    # Check even edges from currently unreachable states.
    out = []
    for policy in options:
        rows = tuple(tuple((_nat(y),_nat(w)) for y,w in row) for row in policy)
        if len(rows)!=n or any(y>=n for row in rows for y,w in row):
            raise ValueError("inconsistent state space")
        out.append(rows)
    return tuple(out)


def _advance(v, rows):
    nxt = [-1]*len(v)  # -1 is unreachable; all true charges are nonnegative.
    for z,a in enumerate(v):
        if a<0:
            continue
        if not rows[z]:
            return None
        for y,w in rows[z]:
            nxt[y] = max(nxt[y],a+w)
    return tuple(nxt)


def _le(a,b):
    return all(x<=y for x,y in zip(a,b))


def optimize(initial,stages):
    """Return (cost, schedule, terminal ledger) or None if impossible.

    initial[z] = initial cost, None means unreachable. State indices and
    option indices start at 0. Inputs must describe all strategies of
    interest; this routine does not check the underlying observability.
    """
    v = tuple(-1 if x is None else _nat(x) for x in initial)
    if not v or max(v)<0:
        raise ValueError("no initial state")
    frontier = {v:()}
    for options in stages:
        stage = _stage(options,len(v))
        keep = {}
        for current,path in frontier.items():
            for i,policy in enumerate(stage):
                future = _advance(current,policy)
                if future is None or any(_le(a,future) for a in keep):
                    continue
                for b in [b for b in keep if _le(future,b)]:
                    del keep[b]
                keep[future] = path+(i,)
        frontier = keep
    if not frontier:
        return None
    c,path,v = min((max(k),p,k) for k,p in frontier.items())
    return c,path,tuple(None if x<0 else x for x in v)


def count_plans(initial,stages,cap,audit=False):
    """Count all feasible policy words, no dominance pruning.

    If audit=True, independently take the determinant over rationals on
    a small graph. One extra parallel arc means one more policy choice.
    """
    _nat(cap)
    v = tuple(-1 if x is None else _nat(x) for x in initial)
    if not v or max(v)<0:
        raise ValueError("no initial state")
    if max(v)>cap:
        return 0
    frontier = {v:(0,1)}
    arcs = []
    size = 1
    for options in stages:
        stage = _stage(options,len(v))
        dest = {}
        for a,(i,q) in frontier.items():
            for policy in stage:
                b = _advance(a,policy)
                if b is None or max(b)>cap:
                    continue
                if b not in dest:
                    dest[b] = (size,0)
                    size += 1
                j,t = dest[b]
                dest[b] = (j,t+q)
                if audit:
                    arcs.append((i,j))
        frontier = dest
    count = sum(q for i,q in frontier.values())
    if audit:
        from fractions import Fraction
        if size>60:
            raise ValueError("direct determinant for small graphs only")
        arcs.extend((i,size) for i,q in frontier.values())
        arcs.append((size,0))
        d = size+1
        a = [[Fraction(int(i==j)) for j in range(d)] for i in range(d)]
        for i,j in arcs:
            a[i][j] -= 1
        # Identity minus a strictly upper triangular matrix, except for
        # the added edge. All pivots before the last are 1.
        for j in range(size):
            if a[j][j]!=1:
                raise ValueError("wrong graph order")
            coeff = a[size][j]
            for k in range(j,d):
                a[size][k] -= coeff*a[j][k]
        if a[size][size]!=1-count:
            raise ValueError("marked return identity failed")
    return count


def _check(n,bits):
    if not _nat(n):
        raise ValueError("n must be positive")
    _nat(bits)


def irregular(n, rates, fees, extra=0, bits=1):
    """Exact finite solution for public, nonstationary updates and prices.

    rates[i] is the number of fresh toggles between epochs i and i+1.
    fees[i] buys a write at the end of i. There is no terminal write.
    """
    _check(n,bits)
    rates,fees = tuple(rates),tuple(fees)
    if len(rates)!=len(fees) or any(_nat(r)>n for r in rates):
        raise ValueError("equal lengths and each rate <= n required")
    for w in fees:
        _nat(w)
    h = len(rates)
    baseline = (n+_nat(extra))*(h+1)
    best = [0]*(h+1)
    link = [h]*h
    for i in range(h-1,-1,-1):
        value,updates = -fees[i],0
        best[i] = -fees[i]
        for j in range(i+1,h+1):
            updates += rates[j-1]
            value += max(n-updates,0)
            if value+best[j] >= best[i]:
                best[i],link[i] = value+best[j],j
    # At index h the sentinel means no further writes.
    i = max(range(h+1),key=lambda j:(best[j],j)) if bits else h
    saved = best[i]
    plan = []
    while i<h:
        plan.append(i)
        i = link[i]
    return dict(cost=baseline-saved, baseline=baseline, saved=saved, epochs=plan)


def refresh(n=24,rate=2,write=18,horizon=25,extra=0,bits=1):
    """Integer formulas. Smallest optimal number of writes; short gaps first.

    Returns a compact schedule even for very long horizons. All costs are
    integer probe equivalents. None for useful_age/threshold = unbounded.
    period = None for no strictly profitable periodic refresh (including
    a static core, for which a single initial write suffices).
    """
    _check(n,bits)
    if _nat(rate)>n or not _nat(horizon):
        raise ValueError("rate must be <= n and horizon positive")
    _nat(write)
    _nat(extra)
    h = horizon-1
    age = (n-1)//rate if rate else None

    def gross(t):
        m = min(t,age) if rate else t
        return n*m-rate*m*(m+1)//2

    def gain(k):
        if not k:
            return 0
        u,v = divmod(h,k)
        return (k-v)*gross(u)+v*gross(u+1)-write*k

    lo,hi = 0,h if bits else 0
    while lo<hi:
        mid = (lo+hi)//2
        if gain(mid+1)>gain(mid):
            lo = mid+1
        else:
            hi = mid
    k = lo
    u,v = divmod(h,k) if k else (0,0)
    baseline = (n+extra)*horizon
    threshold = gross(age) if rate else None
    period = None
    if not bits or (rate and threshold<=write):
        limit = "never"
    elif not rate:
        limit = "once"
    else:
        limit = "periodic"
        # First positive m with m(m+1) >= ceil(2*write/rate).
        m = max(1,isqrt((2*write+rate-1)//rate))
        period = min(age,m+int(rate*m*(m+1)<2*write))
    return dict(n=n,rate=rate,write=write,horizon=horizon,extra=extra,bits=bits,
                baseline=baseline,saved=gain(k),cost=baseline-gain(k),
                writes=k,short=u,short_count=k-v,long=u+1,long_count=v,
                useful_age=age,threshold=threshold,threshold_finite=gross(h),
                long_run=limit,period=period)


def _brute(initial,stages):
    """Independent replay of every option sequence and every history."""
    best = inf
    for plan in product(*stages):
        frontier = [(x,c) for x,c in enumerate(initial) if c is not None]
        for rows in plan:
            if any(not rows[x] for x,c in frontier):
                break
            frontier = [(y,c+w) for x,c in frontier for y,w in rows[x]]
        else:
            best = min(best,max(c for x,c in frontier))
    return None if best==inf else best


def _schedules(n,rates,fees):
    """Exhaust all deterministic schedules, paying reads directly."""
    h = len(rates)
    best = (inf,inf)
    for plan in product((0,1),repeat=h):
        current,price = n,n
        for store,rate,fee in zip(plan,rates,fees):
            if store:
                current,price = 0,price+fee
            current = min(n,current+rate)
            price += current
        best = min(best,(price,sum(plan)))
    return best


def _two_calls(n,r,w):
    """Try every possible one-bit encoder on the first epoch.

    The original parity forces n reads, the initial message is 0. Allow
    writing only when needed, pay w for changing the label. For the
    second epoch find the minimum depth among all adaptive trees.
    """
    states = [(x,d,x^d) for x in range(1<<n) for d in range(1<<r)]
    masks = tuple(sum(1<<i for i,(_,d,y) in enumerate(states)
                      if ((y | (d<<n))>>j)&1) for j in range(n+r))
    target = sum(1<<i for i,(_,d,y) in enumerate(states) if y.bit_count()%2)

    @cache
    def depth(s):
        if s&target in (0,s):
            return 0
        return 1+min(max(depth(s&m),depth(s&~m)) for m in masks if 0<s&m<s)
    best = 2*n
    for labels in range(1<<(1<<n)):
        s = sum(1<<i for i,(x,d,y) in enumerate(states) if labels>>x&1)
        a = depth(s)+w if s else 0
        best = min(best,n+max(a,depth(((1<<len(states))-1)^s)))
    return best


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    # Each profile is a full policy chosen without knowing hidden state.
    # A wrong blind prediction has an invalid row. Inspect costs one.
    zero = (((0,0),),())
    one = ((),((1,0),))
    inspect = (((0,1),),((1,1),))
    assert optimize([0,0],[(zero,one)]) is None
    assert optimize([0,0],[(zero,one,inspect)])[0]==1
    a,b,c = (((0,4),),((1,0),)),(((0,3),),((1,3),)),(((0,0),),((1,4),))
    assert optimize([0,0],[(a,b),(c,)])==(4,(0,0),(4,4))
    rows = [zero,one,inspect,a,b,c,(((1,2),(0,0)),((0,3),)),(((0,1),),((0,0),))]
    count = 0
    for init in ((0,0),(0,None),(None,1)):
        for picks in product(range(len(rows)),repeat=3):
            seq = [(rows[j],rows[(j+1)%len(rows)]) for j in picks]
            ans = optimize(init,seq)
            assert (None if ans is None else ans[0])==_brute(init,seq)
            count+=1
    print("PASS",count,"complete policy and path comparisons")
    count = 0
    for seq in (((a,b),(c,)), ((zero,one,inspect),)*2, (rows[:4],rows[4:])):
        for init in ((0,0),(None,1),(1,0)):
            for threshold in range(10):
                brute = [_brute(init,[(choice,) for choice in word]) for word in product(*seq)]
                assert count_plans(init,seq,threshold,audit=True)==sum(
                    w is not None and w<=threshold for w in brute)
                count+=1
    print("PASS",count,"marked return determinants vs explicit policy words")
    count = 0
    for n in range(1,8):
        for r,w,h in product(range(n+1),range(2*n+1),range(7)):
            ans = refresh(n,r,w,h+1)
            price,k = _schedules(n,[r]*h,[w]*h)
            assert (ans['cost'],ans['writes'])==(price,k)
            assert irregular(n,[r]*h,[w]*h)['cost']==price
            assert (k==0)==(ans['threshold_finite']<=w)
            if ans['period'] is not None:
                p = ans['period']
                val = lambda j:sum(max(0,n-a*r) for a in range(1,j+1))-w
                assert all(val(p)*j >= val(j)*p+int(j<p) for j in range(1,n+3))
            count += 1
    print("PASS",count,"balanced intervals vs all schedules and variable-rate solver")
    count = 0
    for rates in product(range(4),repeat=3):
        for fees in product((0,1,4),repeat=3):
            ans = irregular(3,rates,fees)
            assert ans['cost']==_schedules(3,rates,fees)[0]
            count += 1
    print("PASS",count,"irregular schedules")
    count = 0
    for n in range(1,4):
        for r,w in product(range(n+1),range(n+1)):
            assert _two_calls(n,r,w)==refresh(n,r,w,2)['cost']
            count += 1
    print("PASS",count,"two-epoch all one-bit encoders and adaptive decoders")
    assert irregular(8,[7,0,0,0],[3]*4)==dict(cost=19,baseline=40,saved=21,epochs=[1])
    assert refresh()['cost']==252 and refresh()['period']==4
    assert refresh(bits=0)['cost']==600
    assert refresh(horizon=10**30+1)['writes']==(10**30)//4
    assert refresh(n=3,rate=0,horizon=50)['writes']==1
    for args in [(0,), (2,3), (2,1,-1), (2,1,0,0), (2,True)]:
        try:
            refresh(*args)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")


if __name__=='__main__':
    main()
