"""Direct finite checks of gate budgets, restrictions and reset examples."""
from functools import lru_cache
from itertools import product, combinations
from fractions import Fraction

def edge(x,y):
    return (min(x,y),max(x,y))

def mask(xs,i):
    return sum(((x>>i)&1)<<k for k,x in enumerate(xs))

def subsets(s):
    for n in range(len(s)+1):
        yield from combinations(s,n)

def separated(E,signals,xs):
    for x,y in E:
        i,j=xs.index(x),xs.index(y)
        if all(((f>>i)^(f>>j))&1==0 for f in signals):
            return False
    return True

@lru_cache(None)
def circuits(xs):
    # Negate wires as needed to normalize bit zero to 0.
    full=(1<<len(xs))-1
    norm=lambda w: w^full if w&1 else w
    raw=frozenset(norm(mask(xs,i)) for i in range(3))|{0}
    seen={raw}
    for _ in range(2):
        for pool in list(seen):
            for a,b in combinations(pool,2):
                atoms=(full^(a|b),a&(full^b),b&(full^a),a&b)
                for t in range(16):
                    val=sum(z for k,z in enumerate(atoms) if t>>k&1)
                    seen.add(pool|{norm(val)})
    # Supersets with up to g added distinct wires need at most g gates.
    return raw,tuple(seen)

@lru_cache(None)
def solve(xs,E):
    raw,pools=circuits(xs)
    widths=[3]*3
    for pool in pools:
        size=min(len(s) for s in subsets(tuple(pool-{0})) if separated(E,s,xs))
        for g in range(len(pool-raw),3):
            widths[g]=min(widths[g],size)
    if not E:
        return tuple(widths),0,()
    covers=[s for s in subsets(tuple(raw-{0})) if separated(E,s,xs)]
    by_budget=[set() for _ in range(3)]
    for pool in pools:
        for s in subsets(tuple(pool-{0})):
            if len(s)<=3:
                by_budget[len(pool-raw)].add(frozenset(s))
    witnesses=set()
    full=(1<<len(xs))-1
    for image in product(xs,repeat=len(xs)):
        H=dict(zip(xs,image))
        if not all(edge(H[x],H[y]) in E for x,y in E):
            continue
        Y=tuple(sorted(set(image)))
        pins={w for w in raw if len({w>>xs.index(y)&1 for y in Y})==1}
        t=min(len(pins.intersection(s)) for s in covers)
        signals=[mask(image,i) for i in range(3)]
        needed=frozenset(w^full if w&1 else w for w in signals)-{0}
        if any(needed in by_budget[g] for g in range(t+1)):
            witnesses.add((t,Y))
    return tuple(widths),max(t for t,_ in witnesses),tuple(witnesses)

def test_graph(xs,E):
    W,M,witnesses=solve(xs,E)
    for t,Y in witnesses:
        F=tuple((x,y) for x,y in E if x in Y and y in Y)
        V,m,_=solve(Y,F)
        assert M==m+t
        assert all(W[g]==max(0,t-g)+V[max(0,g-t)] for g in range(3))
    return len(witnesses)

def reset(m):
    states=list(product(range(2),range(1<<m),range(1<<m)))
    active=[(z,a,b) for z,a,b in states if (a if z else b)==0]
    assert len(active)==2**(m+1)
    for g in range(m+1):
        U=(1<<g)-1
        codes={(z,(a|b)&U,a>>g,b>>g) for z,a,b in active}
        assert len(codes)==len(active)
    if m<=2:
        def report(x):
            z,a,b=x
            if x not in active:
                return (Fraction(3,8),)*(m+1)
            return tuple(Fraction(3,4)*v for v in
                         [z]+[((a|b)>>i)&1 for i in range(m)])
        for x,y in combinations(states,2):
            delta=max(abs(v-w) for v,w in zip(report(x),report(y)))
            assert delta==Fraction(3,8)*((x in active)+(y in active))
if __name__=="__main__":
    X=(0,1,2,4)
    counts=[test_graph(X,E) for E in subsets(tuple(combinations(X,2)))]
    assert sum(counts)>64
    print("64 graphs, certified reductions checked",sum(counts))
    for m in range(1,8):
        reset(m)
    print("Reset cases passed for m = 1 through 7.")
