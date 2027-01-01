"""R89. Exact prices when the local upper/lower certificates coincide."""
from itertools import product
from functools import reduce
from operator import xor


def _nat(x, low=0):
    if type(x) is not int or x < low:
        raise ValueError("expected an integer >= "+str(low))
    return x


def calendar(d, fees):
    """d[t][b], b=0 blank, b=i+1 means written at end of i. No terminal write."""
    d = [tuple(map(_nat,row)) for row in d]
    fees = list(map(_nat,fees))
    T = len(d)
    if len(fees)!=T-1 or any(len(row)!=t+1 for t,row in enumerate(d)):
        raise ValueError("expected triangular readings and T-1 fees")
    base=sum(row[0] for row in d)
    val=[(d[-1][b],0) for b in range(T)]
    choice=[None]*(T-1)
    for t in range(T-2,-1,-1):
        a,k=val[t+1]
        on=(a+fees[t],k+1)
        choice[t]=[on<=val[b] for b in range(t+1)]
        val=[(d[t][b]+v,m) for b,(v,m) in
             enumerate(min(x,on) for x in val[:t+1])]
    b=0
    epochs=[]
    reads=[]
    for t in range(T):
        reads.append(d[t][b])
        if t<T-1 and choice[t][b]:
            epochs.append(t)
            b=t+1
    cost,count=val[0]
    paid=sum(fees[i] for i in epochs)
    assert (cost,count)==(sum(reads)+paid,len(epochs))
    gross=[sum(d[t][0]-d[t][i+1] for t in range(i+1,T)) for i in range(T-1)]
    monotone=all(all(x>=y for x,y in zip(row,row[1:])) for row in d)
    if monotone:
        assert (cost==base)==all(w>=s for w,s in zip(fees,gross))
    return dict(cost=cost,baseline=base,saved=base-cost,writes=count,epochs=epochs,
                readings=reads,write_cost=paid,single_gross=gross,monotone=monotone)


def packets(core=12,rates=(1,)*24,fees=(18,)*24):
    """Triples per display and per log. A triple requires two bit probes."""
    core=_nat(core,1)
    sizes=[0]
    for k in rates:
        sizes.append(sizes[-1]+_nat(k))
    d=[[2*core]+[2*min(core,total-sizes[i]) for i in range(t)]
       for t,total in enumerate(sizes)]
    return calendar(d,fees)


def switch(n=24,write=12):
    """Three displays with one repeated pair. Each fixed write slot is charged."""
    n=_nat(n,1)
    w=_nat(write)
    adaptive=2*n+min(n,w)
    fixed=2*n+min(n,2*w)
    return dict(n=n,write=w,baseline=3*n,one_bit=3*n,adaptive=adaptive,
                fixed=fixed,saved=3*n-adaptive,adaptive_gain=fixed-adaptive,
                minimum_labels_for_saving=3 if w<n else None)


def mux(t):
    return (t>>(1+(t&1)))&1


def value(xs):
    return reduce(xor,map(mux,xs),0)


def admissible(log):
    special=[(q>>1) in (0,3) for q in log]
    return not any(u and v for u,v in zip(special,special[1:]))


def exhaustive(d,fees):
    def cost(ws):
        b=z=0
        for t,row in enumerate(d):
            z+=row[b]
            if t in ws:
                b=t+1
                z+=fees[t]
        return z,len(ws),ws
    return min(cost([i for i,a in enumerate(bits) if a]) for bits in
               product((0,1),repeat=len(fees)))


def check_blocks():
    # Local replacement for each single known bit, from every triple.
    for q in range(8):
        for j in range(3):
            assert any(mux(u)!=mux(q) and (u^q)&(1<<j)==0 for u in range(2,6))
    # For all legal logs up to length three, replace one symbol.
    for log in product(range(8),repeat=3):
        if admissible(log):
            for j in range(3):
                for u in range(2,6):
                    assert admissible(log[:j]+(u,)+log[j+1:])
    # Independently project the effective suffix to visible bits and target.
    # Every sub-threshold projection of every row must occur for both answers.
    from itertools import combinations
    checks=0
    for k,m in ((1,1),(1,2),(2,1),(2,2)):
        for initial in (0,1):
            rows=[set(),set()]
            for log in product(range(8),repeat=m):
                if not admissible(log):
                    continue
                v=initial^value(log)
                for x in product(range(8),repeat=k):
                    if value(x)==v:
                        rows[v].add(sum(q<<(3*j) for j,q in enumerate(x+log)))
            for r in range(2*min(k,m)):
                for a in combinations(range(3*(k+m)),r):
                    p=sum(1<<j for j in a)
                    assert {x&p for x in rows[0]}=={x&p for x in rows[1]}
                    checks+=1
    print("PASS nonlinear triples, adjacent exclusion and",checks,"paired projections")


def check_switch():
    # Label 0 defaults to the odd branch, 2 means even, 1 means odd y.
    checked=0
    for n in range(1,7):
        for x,y in product(range(1<<n),repeat=2):
            first=x.bit_count()%2
            seq=(x, y if first else x, y)
            m=0
            charge=0
            reads=0
            for t,word in enumerate(seq):
                if t==0 or (t==1 and m!=2) or (t==2 and m==2):
                    v=word.bit_count()%2
                    reads+=n
                else:
                    v=int(m==1)
                assert v==word.bit_count()%2
                if t==0 and not v:
                    m=2
                    charge+=1
                elif t==1 and m!=2:
                    m=v
                    charge+=1
            assert (reads,charge)==(2*n,1)
            checked+=1
    # All possible label assignments to y on the odd branch, and either
    # label from one fixed even history. One class has full last display.
    nmap=0
    for n in range(1,5):
        full=(1<<(1<<n))-1
        for j in range(full+1):
            for tag in (0,1):
                parts=[j,full^j]
                assert parts[tag] or parts[1-tag]==full
                nmap+=1
    print("PASS",checked,"three-label trajectories and",nmap,"one-bit label maps")


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    from random import Random
    rng=Random(89)
    check_blocks()
    check_switch()
    assert switch()["adaptive_gain"]==12
    assert packets()["epochs"]==[0,4,8,12,16,20] and packets()["cost"]==252
    tests=0
    for t in range(1,11):
        for trial in range(120):
            fees=[rng.randrange(30) for _ in range(t-1)]
            d=[[rng.randrange(30) for _ in range(i+1)] for i in range(t)]
            if trial%2:
                for row in d:
                    row.sort(reverse=True)
            got=calendar(d,fees)
            assert (got["cost"],got["writes"],got["epochs"])==exhaustive(d,fees)
            tests+=1
    print("PASS",tests,"triangular price tables versus all fixed calendars")


if __name__=="__main__":
    main()
