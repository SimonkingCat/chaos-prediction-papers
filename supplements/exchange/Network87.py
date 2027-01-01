"""R87 one-step forecast on all 29 starts. Generate actual decision trees.
Run --emit to print the canonical machine-readable witness (network.json).
"""
from collections import Counter
from functools import cache
from itertools import combinations
import json
import sys
if __package__:
    from .Circuits import Circuit, positions
    from .Transfers import Transfer
    from ..decision.snapshot import F, START
else:
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from supplements.exchange.Circuits import Circuit, positions
    from supplements.exchange.Transfers import Transfer
    from supplements.decision.snapshot import F, START

SITES = (1,2,4,6,7)
# The initial memory bits are both open. On the first update sites 3
# and 5 feed the memory, not the seven physical outputs being requested.
ROWS = tuple(511-x for x in START if x & 20 == 20)
VALUES = tuple(F[511^x] & 127 for x in ROWS)
FULL = (1<<len(ROWS))-1
RAW = tuple(sum(1<<i for i,x in enumerate(ROWS) if x>>(j-1)&1) for j in SITES)


def label_tree(labels, subset=FULL):
    """Depth and optimal tree. Internal node [site, open, closed], integer leaf."""
    @cache
    def solve(S):
        outputs = {labels[i] for i in positions(S)}
        if len(outputs)==1:
            return 0, next(iter(outputs))
        best = None
        for j,w in zip(SITES,RAW):
            if not (0 < S&w < S):
                continue
            a,left = solve(S&~w)
            b,right = solve(S&w)
            d = 1+max(a,b)
            if best is None or best[0]>d:
                best = d,[j,left,right]
        return best
    return solve(subset)


def trace(tree, x):
    while isinstance(tree,list):
        tree = tree[1+((x>>(tree[0]-1))&1)]
    return tree


def matrix(p,b):
    if min(p,b)==0:
        return 5
    if b==1 and p==2:
        return 4
    return max(0,5-p,4-b)


def plan_prep(p,b):
    """Choose a witnessed design. Row masks refer to ROWS in this file."""
    if min(p,b)==0:
        return (FULL,)
    if p<=b or p<=2:
        if min(p,b)<=4:
            return tuple(Circuit(FULL,RAW).cells(RAW[:min(p,b)]).values())
    if b==1:
        return (30260,FULL^30260)
    if b==2:
        return (38920,17456,451,8708)
    if b==3:
        return (11,96,768,1024,6144,8196,16400,32896)
    return tuple(sum(1<<i for i,v in enumerate(VALUES) if v==z) for z in sorted(set(VALUES)))


def message(labels, cells):
    return tuple(next(j for j,h in enumerate(cells) if h>>i & 1)
                 for i in range(len(labels)))


def witness(cells):
    assert all(cells) and sum(h.bit_count() for h in cells)==16
    labels = message(ROWS,cells)
    d,enc = label_tree(labels)
    plans = [label_tree(VALUES,h) for h in cells]
    for x in START:
        row = x^511
        msg = trace(enc,row)
        assert trace(plans[msg][1],row)==F[x]&127
    return dict(before=d, bits=(len(cells)-1).bit_length(), after=max(k for k,_ in plans),
                cells=cells, generate=enc, predict=[p for _,p in plans])


def verify(emit=False):
    if not __debug__:
        raise RuntimeError("assertions required")
    assert len(ROWS)==16 and len(set(VALUES))==13 and len(START)==29
    assert all((F[x]&127)==(F[x|20]&127) for x in START)
    task = Transfer([[1<<v for v in VALUES]], RAW)
    assert task.depth()==5

    def price(out):
        return max(task.worst[S] for S in c.cells(out).values())
    c = Circuit(FULL,RAW)
    good = set()
    counts = Counter()
    generation = Counter()
    for h in range(1<<15):
        d = max(task.worst[h],task.worst[FULL^h])
        counts[d]+=1
        if d==3:
            good.add(h)
            generation[label_tree([h>>i & 1 for i in range(16)])[0]]+=1
    assert counts=={3:696,4:28379,5:3693}
    assert generation=={3:117,4:579}
    assert all(price([v])==4 for v in RAW)
    # Does any set of up to three fixed sites suffice to form a winning bit?
    for wires in combinations(RAW,3):
        cells = list(c.cells(wires).values())
        assert all(any(0 < S & h < S for S in cells) for h in good)
    # A circuit's last of g paid gates may be assumed sent if indispensable.
    # Exhaust all pools within 2 gates. For 4 bits and <=3 gates we would
    # need at least three earlier wires leaving <=2 answers in every cell.
    short = set()
    triples = set()
    for g,level in enumerate(c.layers(RAW,2)):
        for pool in level:
            assert not (pool & good)
            for i,j in combinations(sorted(pool),2):
                short.update(good.intersection(c.gates(i,j)))
            for wires in combinations(sorted(pool),3):
                if wires in triples:
                    continue
                triples.add(wires)
                cells = c.cells(wires).values()
                assert any(len({VALUES[i] for i in positions(S)})>=3 for S in cells)
                assert price(wires)>=2
            if g<=1:
                assert all(price(out)>=3 for out in combinations(pool,2))
    assert len(triples)==12685 and len(short)==18
    assert all(label_tree([h>>i & 1 for i in range(16)])[0]==4 for h in short)
    a,b,c4,f,g7 = RAW
    send = ((), ((g7&~a)^b^c4,), (g7^b,a|c4),
            (g7^a,g7^b,g7^c4), (g7^a,g7^b,g7^c4,c4^f),RAW)
    # Gate costs are clear from these expressions. The fourth-output lower
    # bound also rules out direct transmission of any four original wires.
    assert [price(out) for out in send]==[5,3,2,1,0,0]
    assert c.norm(send[1][0]) in short
    cheap_read = a^((a&~g7)|b)^c4
    assert cheap_read==30260 and price((cheap_read,))==3
    assert label_tree([cheap_read>>i & 1 for i in range(16)])[0]==3
    cert = dict(rows_closed=ROWS, values_open=VALUES, adaptive={}, gate={})
    for p in range(6):
        for bcap in range(6):
            w = witness(plan_prep(p,bcap))
            assert w["before"]<=p and w["after"]==matrix(p,bcap) and w["bits"]<=bcap
            cert["adaptive"][f"{p},{bcap}"]=w
    for bcap,out in enumerate(send):
        groups = c.cells(out)
        w = witness(tuple(groups.values()))
        for state in START:
            projected = (511^state)&~20
            row = ROWS.index(projected)
            code = sum(((v>>row)&1)<<j for j,v in enumerate(out))
            j = list(groups).index(code)
            assert trace(w['predict'][j],511^state)==F[state]&127
        w["codes"] = list(groups)
        w["gates"] = (0,3,2,3,4,0)[bcap]
        w["wires"] = out
        cert["gate"][str(bcap)]=w
    data = json.dumps(cert,sort_keys=True,separators=(",",":"))+"\n"
    if emit:
        print(data,end="")
    else:
        from pathlib import Path
        assert data==Path(__file__).with_name("network.json").read_text(encoding="utf-8")
        print("PASS 29 starts, 16 representatives, 13 targets, 32768 binary partitions")
        print("PASS 696 optimal partitions, 117 generated in 3 probes, 18 by 3 gates, disjoint")
        print("PASS 12685 earlier triples, 36 adaptive budgets and 6 gate plans on 29 states")


if __name__=="__main__":
    verify(sys.argv[1:]==["--emit"])
