"""Infinite-horizon total changes under independent uniform shocks. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json

if __package__:
    from . import Budget
    from ..renewal import Cycles
else:
    import Budget
    from supplements.renewal import Cycles

S = Budget.S


def _stats(vals):
    worst = max(vals.values())
    return dict(maximum=worst, average=sum(vals.values()) / len(vals),
                attaining=sorted(1023-x for x,v in vals.items() if v == worst))


def evaluate(menu, labels, mode="optimized"):
    """Evaluate a listed witness. Modes: original, initial, optimized.
    Return exact values, including modified choices (vertex -> new first tag).
    """
    if mode not in ("original", "initial", "optimized"):
        raise ValueError("unknown policy")
    H = Budget.CAPS[menu][labels]
    D = Budget.MENU[menu]
    rows = Budget.network(D)
    data = json.loads((Budget.ROOT/"witness.json").read_text())[menu][str(labels)]
    L = {int(x):tags for x,(tags,_) in data.items()}
    post = {x:Counter(y for _,y in S._edges(x,D)) for x in rows}
    # Regardless of labels, every row reaches the absorbing row in at
    # most this many steps along at least one path of positive probability.
    close = {0}
    assert set(post[0]) == close
    for _ in range({"single":5, "joint":3}[menu]):
        close |= {x for x,children in post.items() if close.intersection(children)}
    assert close == set(rows)
    A,B = S.A,S.B
    assert set(L[A]) == set(L[B]) and not post[A][A] and not post[B][B]

    @cache
    def first(x):
        if mode == "optimized" or (mode == "initial" and x in S.INIT):
            return min(L[x],key=lambda m:value(x,m))
        return L[x][0]

    def exit_cost(y,m):
        z = m if m in L[y] else first(y)
        return int(m!=z) + value(y,z)

    @cache
    def value(x,m):
        if x in (A,B):
            return pair(m)[int(x==B)]
        remaining = sum(post[x].values()) - post[x][x]
        if not remaining:
            return Fraction(0)
        return sum(c*exit_cost(y,m) for y,c in post[x].items() if x!=y)/remaining

    @cache
    def pair(m):
        def part(x,y):
            n = sum(post[x].values())
            return (sum((c*exit_cost(z,m) for z,c in post[x].items() if z!=y),
                        Fraction(0))/n, Fraction(post[x][y],n))
        a,p = part(A,B)
        b,q = part(B,A)
        assert p*q < 1
        return (a+p*b)/(1-p*q),(b+q*a)/(1-p*q)

    # Recompile the selected table. Check every shock with its multiplicity,
    # even when several masks lead to identical observations.
    w = {x:([first(x)]+[m for m in ls if m!=first(x)],data[str(x)][1])
         for x,ls in L.items()}
    table = Budget.compile_table(rows,w,labels,H)
    for x,ls in L.items():
        if mode == "optimized":
            assert max(value(x,m) for m in ls) <= 1+value(x,first(x))
        for m in ls:
            total = Fraction(0)
            for o,y in S._edges(x,D):
                a,z = table[m,o]
                assert a == y%128 and z in L[y]
                total += int(z!=m)+value(y,z)
            assert total == value(x,m)*sum(post[x].values())
            assert 0 <= value(x,m) <= w[x][1]
    # Check that the certified upper bound is still attained after reordering.
    peak = {(x,m):0 for x,ls in L.items() for m in ls}
    for _ in range(len(peak)):
        next_peak = {}
        for x,m in peak:
            best = 0
            for y in post[x]:
                z = m if m in L[y] else first(y)
                best = max(best,int(m!=z)+peak[y,z])
            next_peak[x,m] = best
        peak = next_peak
        if max(peak[x,first(x)] for x in S.INIT)==H:
            break
    else:
        raise AssertionError("given cap not attained")
    vals = {x:value(x,first(x)) for x in S.INIT}
    return dict(**_stats(vals), cap=H, changed={x:first(x) for x in sorted(rows)
                                        if first(x)!=L[x][0]}, values=vals)


def lag(menu):
    r = Cycles.uniform(Budget.MENU[menu])
    return dict(maximum=Fraction(r["maximum"]), average=Fraction(r["average"]),
                attaining=r["attaining"])


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    for menu,items in Budget.CAPS.items():
        r = lag(menu)
        print(menu,"lag",r["maximum"],r["average"])
        for k in items:
            prev = None
            for mode in ("original","initial","optimized"):
                r = evaluate(menu,k,mode)
                if prev is not None:
                    assert all(v<=prev[x] for x,v in r["values"].items())
                if mode == "optimized":
                    assert prev == r["values"]
                prev = r["values"]
                print(menu,k,mode,r["maximum"],r["average"],
                      "changed",len(r["changed"]))


if __name__ == "__main__":
    main()
