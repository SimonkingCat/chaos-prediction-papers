"""Exact safety and fee certificates for a seven-site threshold system."""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

A = ((1,0,3,0,0,2,2),
     (0,3,0,3,3,1,1),
     (1,1,3,3,0,0,0),
     (1,1,0,0,3,0,2),
     (0,2,1,3,0,1,0),
     (1,0,1,0,0,3,0),
     (2,1,3,0,3,0,1))
theta = (6,6,7,6,6,4,4)


def natural(x):
    return sum((sum(w for j, w in enumerate(row) if x >> j & 1) >= t) << i
               for i, (row, t) in enumerate(zip(A, theta)))


free = list(map(natural, range(128)))
FULL=127
ALL=tuple(range(7))
STATES=(FULL,)+tuple(FULL^(1<<i) for i in ALL)
INF=float('inf')   # only used as an order sentinel, never rounded or serialized
prices=(3,4,4,4,4,4,1)
COST={a:sum(c for j,c in enumerate(prices) if a>>j&1) for a in range(128)}
FIX=tuple(FULL^free[x] for x in STATES[1:])
BAD={a:0 if a.bit_count()>=6 else sum(1<<j for j,b in enumerate(FIX) if b&~a) for a in COST}


def ids(mask):
    return [i+1 for i in ALL if mask>>i&1]


def outcomes(x,a):
    y=free[x]
    return frozenset((y&~s)|a for s in (0,1,2,4,8,16,32,64))


def physical_check():
    for a in COST:
        for x in STATES:
            possible=outcomes(x,a)
            safe=all(y.bit_count()>=6 for y in possible)
            assert safe==(a.bit_count()>=6 or ((FULL^free[x])&~a)==0)
            if safe:
                entire={z for z in STATES if (z&a)==a}
                assert possible==entire or (a.bit_count()==6 and possible=={a})
    assert min(COST[a] for a in COST if a.bit_count()>=6)==20
    return FIX


class Guard:
    """Public state is the previous intervention mask. FULL means healthy.
    A dictionary maps the states of interest to prices. Missing = infeasible.
    """
    def __init__(self,k,r,scale=1):
        assert 1<=k<=7 and 0<=r<=7
        self.scale=scale
        self.k=k
        self.r=r
        self.actions=tuple(a for a in COST if a.bit_count()<=k)
        self.states=self.actions+(() if k==7 else (FULL,))
        self.need={p:[j for j in ALL if not p>>j&1] for p in self.states}
        self.default={p:tuple(a for a in self.actions if (BAD[a]&~p).bit_count()<=r)
                      for p in self.states}

    def operator(self,v):
        """Worst one-round bill plus future potential, in scaled units.
        """
        w={a:self.scale*COST[a]+v[a] for a in self.actions if a in v}
        branch=[min((c for a,c in w.items() if not BAD[a]>>j&1),default=INF) for j in ALL]
        ret={}
        for p in self.states:
            u=min((w[a] for a in self.default[p] if a in w),default=INF)
            z=max([u]+[branch[j] for j in self.need[p]])
            if z!=INF:
                ret[p]=z
        return ret

    def policy(self,p,v):
        w={a:self.scale*COST[a]+v[a] for a in self.actions if a in v}
        a=min((a for a in self.default[p] if a in w),key=lambda i:(w[i],i))
        choices={}
        for j in self.need[p]:
            if BAD[a]>>j&1:
                choices[j]=min((i for i in w if not BAD[i]>>j&1),key=lambda i:(w[i],i))
        return a,choices

    def kernel(self):
        valid=set(self.states)
        for h in range(1,len(valid)+2):
            nxt=set(self.operator(dict.fromkeys(valid,0)))
            if FULL not in nxt:
                return None,h
            if valid==nxt:
                return valid,None
            valid=nxt
        raise AssertionError('nonterminating safety loop')

    def requirements(self,rate,steps):
        v=dict.fromkeys(self.states,0)
        yield v
        for _ in range(steps):
            raw=self.operator(v)
            v={x:max(0,w-rate) for x,w in raw.items()}
            yield v

    def potential(self,rate):
        """Sufficient and necessary certificates at a proposed rate.
        Domain restricted to the safety kernel. p is minimal nonnegative
        credit. Lower potential z proves no smaller long-run rate.
        """
        domain,loss=self.kernel()
        if loss:
            assert self.k<=5
            return dict(loss=loss)
        v=dict.fromkeys(domain,0)
        z=v.copy()
        hi=None
        for _ in range(64):
            raw=self.operator(v)
            v2={x:max(0,w-rate) for x,w in raw.items()}
            if v2==v:
                hi=v2
                break
            v=v2
        assert hi is not None
        for _ in range(64):
            raw=self.operator(z)
            nxt={x:min(z[x],w-rate) for x,w in raw.items()}
            if nxt==z:
                break
            z=nxt
        assert self.verify(hi,z,rate)
        return dict(rate=rate,reserve=hi[FULL],size=len(hi),upper=hi,lower=z)

    def verify(self,hi,z,rate):
        """Check domain, startup credit by finite horizon, policy and lower bound."""
        domain,loss=self.kernel()
        assert not loss and set(hi)==domain==set(z)
        assert min(hi.values())>=0 and all(type(v)==int for v in (*hi.values(),*z.values()))
        lo=self.operator(z)
        for p in domain:
            assert lo[p]>=z[p]+rate
            a,branch=self.policy(p,hi)
            assert len(branch)<=self.r
            for state in STATES:
                if (state&p)!=p:
                    continue
                choice=next((arm for j,arm in branch.items() if not state>>j&1),a)
                assert choice in domain and choice.bit_count()<=self.k
                assert self.scale*COST[choice]+hi[choice]<=rate+hi[p]
                assert choice.bit_count()>=6 or not ((FULL^free[state])&~choice)
        for v in self.requirements(rate,64):
            if v==hi:
                return True
        raise AssertionError('no finite witness for minimal reserves')


# The target rates are in half units. Negative entries denote failure dates.
for k, row in enumerate(((-2,-2,-2), (-2,-3,16), (-5,18,16), (22,18,16),
                         (22,18,16), (21,18,16), (21,18,16)), 1):
    for probes in range(8):
        target = row[min(probes, 2)]
        model = Guard(k, probes, scale=2)
        proof = model.potential(max(0, target))
        if target < 0:
            assert proof["loss"] == -target
        else:
            assert proof["rate"] == target and proof["reserve"] == 0
    print("Capacity", k, "verified all eight probe budgets")
g = Guard(2, 2)
values = list(g.requirements(7, 6))
assert values[5][FULL] == 0 and values[6][FULL] > 0
domain, _ = g.kernel()
assert min(COST[x] for x in domain if x in g.actions) == 4
assert 2 in domain and 0 not in domain
print("Forced opening protection and failure at update six checked")

ACTIONS = tuple(a for a in COST if a.bit_count() <= 4)
ROOTS = ACTIONS + (FULL,)
STOP = {p: tuple(a for a in ACTIONS if not BAD[a] & ~p)
        for p in range(FULL + 1)}
SCALE = 40  # includes the denominators of all certificate endpoints and rates


def rate(fee):
    """Exact sustainable rate for a nonnegative rational probe price."""
    fee = Q(fee)
    if fee < 0:
        raise ValueError('negative probe price')
    return min(Q(11), max(8 + fee, 4 + 7 * fee / 2))


def bellman(v, fee):
    """Minimize worst bill plus continuation, all quantities in scaled integers."""
    w = {a: SCALE * COST[a] + v[a] for a in ACTIONS}
    single = [min(w[a] for a in STOP[FULL ^ (1 << j)]) for j in ALL]
    u = {}
    for p in range(FULL, -1, -1):
        bills = [w[a] for a in STOP[p]]
        bills.extend(fee + max(single[j], u[p | (1 << j)])
                     for j in ALL if not p >> j & 1)
        u[p] = min(bills)
    return {p: u[p] for p in ROOTS}


def potential(fee, upper, seed=None):
    """Search only. The independent tree check below verifies the inequalities."""
    v = dict.fromkeys(ROOTS, 0) if seed is None else seed.copy()
    unit, target = SCALE * fee, SCALE * rate(fee)
    assert unit.denominator == target.denominator == 1
    for _ in range(128):
        raw = bellman(v, int(unit))
        nxt = {p: (max(0, raw[p] - int(target)) if upper
                   else min(v[p], raw[p] - int(target))) for p in ROOTS}
        if nxt == v:
            return int(unit), int(target), v
        v = nxt
    raise AssertionError('potential search did not stabilize')


def common_trees(left, right, upper):
    """Upper: one tree with all leaves good at both endpoints.
    Lower: every tree has at least one leaf good at both endpoints.
    """
    for _, _, v in (left, right):
        assert set(v) == set(ROOTS) and all(type(x) is int for x in v.values())
        if upper:
            assert min(v.values()) >= 0 and v[FULL] == 0
    choose, replies = (any, all) if upper else (all, any)
    for start in ROOTS:
        @lru_cache(None)
        def leaf(a, depth):
            for unit, target, v in (left, right):
                excess = SCALE * COST[a] + depth * unit + v[a] - v[start] - target
                if (upper and excess > 0) or (not upper and excess < 0):
                    return False
            return True

        @lru_cache(None)
        def tree(p):
            depth = (p ^ start).bit_count()
            stop = choose(leaf(a, depth) for a in STOP[p])
            probes = []
            for j in ALL:
                bit = 1 << j
                if p & bit:
                    continue
                hit = choose(leaf(a, depth + 1) for a in STOP[FULL ^ bit])
                probes.append(replies((hit, tree(p | bit))))
            return choose([stop] + probes)

        assert tree(start), (start, upper, left[0], right[0])


def verify():
    if not __debug__:
        raise RuntimeError('run without -O to check the certificates')
    physical_check()
    assert len(ROOTS) == 100
    # Zero reads: repeat masks {3,5,7}, {3,5,6,7} from healthy.
    assert 84 in STOP[FULL] and 116 in STOP[84] and 84 in STOP[116]
    assert (COST[84], COST[116]) == (9, 13)
    knots = (Q(0), Q(3, 2), Q(8, 5), Q(2))
    hi = [potential(x, True) for x in knots]
    lo = [potential(x, False) for x in knots]
    for i in range(3):
        low_left = lo[i]
        if i == 2:
            # A different valid lower potential at the kink shares replies with 2.
            low_left = potential(knots[i], False, lo[i + 1][2])
        common_trees(hi[i], hi[i + 1], True)
        common_trees(low_left, lo[i + 1], False)
        print(f'[{knots[i]}, {knots[i+1]}] upper and lower verified at all 100 roots')
    print('[2, infinity) lower by monotonicity, upper by no-read 9/13 cycle')
    samples = (0, 1, Q(3, 2), Q(8, 5), Q(7, 4), 2, 3)
    expected = (8, 9, Q(19, 2), Q(48, 5), Q(81, 8), 11, 11)
    assert tuple(map(rate, samples)) == expected
    for x in samples:
        print(f'fee={x} rate={rate(x)} minimum_initial_reserve=0')


if __name__ == '__main__':
    verify()
