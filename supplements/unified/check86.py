"""Rebuild the exact frontier and cross-check every gate/label/error/delay cap."""
from unified86 import (compute, project, V, wait, START, export, replay, policy,
                       HERE, solve, cuts, circuits, inf, enumerate_rows)
from audit86 import by_capacity, fixed_sites


def cost(f,g,m,e,t):
    width = (m-1).bit_length()
    return min((c for q,a,b,k,r,s,c in f if a<=g and b<=width and k<=m
                and r<=e and s<=-t), default=inf)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert len(START)==29 and set(map(V.__getitem__, START)) == {0,2,4,6,8,10,12,14,18}
    assert V[wait([508],3)[0]]==inf
    f, free = compute()
    assert (len(f),len(free)) == (61,44)
    assert project(f).keys() == free.keys()
    assert project(f,True,2).keys() == project(free,True).keys()
    assert project(f,False,2).keys() ^ free.keys() == {(3,0,2,3,9,-1,24)}
    assert export(f) == (HERE/'frontier.json').read_text(encoding='utf-8')
    print("All partitions by q:", [len(cuts(q)) for q in range(4)])
    print("Bounded (partition, wire count) pairs:",[len(circuits(q)) for q in range(4)])
    print("Pareto rows",len(f),"ignoring gate cost",len(free))
    print("Optimal projections: 2 gates if entry cap absent, 3 in general")
    for key, witness in f.items():
        replay(key, policy(key,witness),determinant=True)
    print("PASS",len(f)*len(START),"initial-state replays and",sum(k[3] for k in f),
          "marked graph certificates")
    independent = by_capacity()
    for (g,m,e,t),v in independent.items():
        assert cost(free if g==inf else f,g,m,e,t) == v, (g,m,e,t,v)
    print("PASS reverse catalogue cross-check",len(independent),"caps (including E=infinity)")
    for m in range(1,8):
        k = min(g for g in range(4) if all(cost(f,g,m,e,t)==cost(free,0,m,e,t)
                for e in range(10) for t in range(3)))
        print("capacity",m,"uniform gates",k)
    for sites in ('346','457'):
        selected = tuple(int(i)-1 for i in sites)
        bounded, unlimited = enumerate_rows(3,selected)
        for (g,m,e,t),v in fixed_sites(sites).items():
            assert cost(unlimited if g==inf else bounded,g,m,e,t)==v
    print("PASS two fixed-layout regressions")
    # E=6: exact survival of fee 18 under additive serial delays.
    for h in range(5):
        for d in range(12):
            for l in range(13):
                r = solve(start=str(h)+'/12',gate=str(d)+'/12',bit=str(l)+'/12')
                assert (r is not None and r['fee']==18) == (h+min(3*l,d+2*l)<12)
    assert solve(error=5,b=1) is None
    assert solve(start=3) is None
    assert solve(error=6,b=2,g=1,bit='1/3',gate='1/3')['fee']==22
    assert solve(error=6,b=2,g=1,bit='1/3',gate='1/4')['fee']==18
    assert solve(error=6,b=2,g=2,bit='1/3',gate='1/3')['fee']==22
    assert solve(error=6,b=2,g=1,bit='1/2',gate='1/3')['fee']==30
    assert solve(error=6,b=2,g=2,bit='1/2',gate='1/3')['fee']==24
    assert solve(error=9,q=0,b=0)['fee']==36
    assert solve(error='599/100',g=1,b=2)['fee']==28
    print("PASS serial delay boundaries, 780 grid points and edge cases")


if __name__ == '__main__':
    main()
