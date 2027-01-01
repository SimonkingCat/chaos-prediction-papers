"""Model-independent finite solver with positive and negative certificates.

Cells are tuples of histories. A model supplies exact local (price, plan)
pairs. The plan may be an entire causal continuation. Infinite price means
no such plan. The callback must be monotone under restriction of a cell.
"""
from dataclasses import dataclass
from math import inf


@dataclass
class Result:
    price: object
    design: object
    decoder: dict
    obstructions: dict


def finite(designs, cell):
    """designs[d][x] = received message. Each reachable history occurs once.
    Return a policy at the optimum and one inclusion-minimal obstruction to
    any strictly lower price per design. If optimum is infinite, every
    obstruction excludes ALL finite prices. Handles ties and cost zero.
    """
    local, bottlenecks = {}, {}
    for d, encoder in designs.items():
        parts = {}
        for x, msg in encoder.items():
            parts.setdefault(msg, []).append(x)
        if not parts:
            raise ValueError("designs require at least one history")
        plans = {}
        worst = -1
        for msg, xs in parts.items():
            v, p = cell(d, tuple(xs))
            if not v >= 0:
                raise ValueError("need a nonnegative ordered cost or infinity")
            if v > worst:
                worst, bottlenecks[d] = v, tuple(xs)
            plans[msg] = p
        local[d] = (worst, plans)
    if not local:
        return Result(inf, None, {}, {})
    pick = min(local, key=lambda d: local[d][0])
    optimum, decoder = local[pick]
    obstructions = {}
    for d, xs in bottlenecks.items():
        group = xs
        for x in xs:
            trial = tuple(y for y in group if y != x)
            if trial and cell(d,trial)[0] >= optimum:
                group = trial
        obstructions[d] = group
    if optimum == inf:
        pick, decoder = None, {}
    return Result(optimum, pick, decoder, obstructions)


def matrix(plans, price):
    """Build a cell function from plans[d] and price(d,history,plan)."""
    pools = {d: tuple(ps) for d, ps in plans.items()}

    def cell(d, xs):
        choices = ((max(price(d,x,p) for x in xs),p) for p in pools[d])
        return min(choices, key=lambda pair: pair[0], default=(inf,None))
    return cell


def check():
    # Every two histories admit a common action at cost 1. All three cost 7.
    worlds = range(3)
    plans = {d: range(4) for d in (0,1)}
    def price(d,x,p):
        return 7 if p == 3 else 1 if x != p else inf
    cell = matrix(plans,price)
    enc = {0: {x:0 for x in worlds}, 1: {x:x==2 for x in worlds}}
    a = finite({0:enc[0]},cell)
    assert a.price == 7 and a.decoder[0] == 3 and len(a.obstructions[0]) == 3
    a = finite(enc,cell)
    assert a.price == 1 and a.design == 1
    assert finite({0:enc[0]},matrix({0: range(3)},price)).price == inf
    # R81 example. Under every design, the exact cell is evaluated directly
    # by the forward oracle, not by a precomputed frontier.
    from unified86 import START, quote, minimal, common, wait
    def evaluate(d, xs):
        lo, hi = quote(xs)
        if hi-lo > 12:
            return inf, None
        fee, word = common(minimal(wait(xs,1)))
        return fee, ((lo+hi)//2,word)
    family = {d:{x:x&d for x in START} for d in range(128) if d.bit_count()<=3}
    ans = finite(family,evaluate)
    assert ans.price == 24 and len(ans.obstructions)==64
    for d, group in ans.obstructions.items():
        assert len({family[d][x] for x in group})==1
        assert evaluate(d,group)[0] >= ans.price
        for x in group:
            sub = tuple(y for y in group if y!=x)
            assert not sub or evaluate(d,sub)[0] < ans.price
    print("PASS finite solver, 3-way conflict and 64 minimal lower witnesses")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
