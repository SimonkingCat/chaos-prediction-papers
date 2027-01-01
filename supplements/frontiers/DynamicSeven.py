"""R88. Static labels, clock and actual rewrites in the seven-group network.

All 29 trajectories enter a common 2-periodic tail after 13 steps. Memory
is initialized from the original seven physical bits. Then a single table
sees only (clock phase, current physical bits, current message).
"""
from itertools import combinations
from math import lcm
from pathlib import Path
import sys

if __package__:
    from ..decision.snapshot import START, F
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from supplements.decision.snapshot import START, F


def orbit():
    levels = [START]
    while True:
        nxt = tuple(F[x] for x in levels[-1])
        if nxt in levels:
            first = levels.index(nxt)
            return levels, first, len(levels)-first
        levels.append(nxt)


ROWS, TAIL, LOOP = orbit()
CLOSED = tuple(511-x for x in START)
STATIC = {
    4: "33234411100004231003222240313",
    5: "33122200011113020012214431202",
    7: "11200033311221401100222213000",
}
SPECIAL_START = "11310022231221301100222203100"  # P=7, t=0 separate
# After initialization. Keys are (physical open mask, current label).
INITIAL = "00211102233221200012312203111"
CHANGE = {(95,1): 3, (107,2): 3, (111,3): 2, (122,0): 3}


def at(t):
    return ROWS[t if t<TAIL else TAIL + (t-TAIL) % LOOP]


def edge(a,b):
    return min(a,b), max(a,b)


def clashes(period=None, start=0):
    """Witness for each edge. None = full clock. Include self-conflicts."""
    end = TAIL + (LOOP if period is None else lcm(LOOP,period))
    seen, edges = {}, {}
    for t in range(start,end):
        phase = t if period is None else t % period
        for u,x in zip(CLOSED,at(t)):
            key = phase,x&127
            out = F[x]&127
            for v,s,y in seen.get(key,()):
                if y!=out:
                    edges.setdefault(edge(u,v), (u,t,v,s,key,out,y))
            seen.setdefault(key,[]).append((u,t,out))
    return edges


def label(u,period=None):
    """Static two-bit encoder for a full clock or any P>=8."""
    if period in (8,9) and u==96:
        return 2
    a,b,c,d,e = ((u >> i) & 1 for i in (1,2,3,4,6))
    return (a^c^d^e) + 2*(a^b^(d & (1^a^c)))


def frozen_table(period=None, start=0, codes=None):
    """Construct only actual keys. Full time t>=13 is reduced to 13 or 14."""
    codes = tuple(label(u,period) for u in CLOSED) if codes is None else tuple(map(int,codes))
    end = TAIL+(LOOP if period is None else lcm(LOOP,period))
    result = {}
    for t in range(start,end):
        for x,m in zip(at(t),codes):
            key = (t if period is None else t%period, x&127, m)
            y = F[x]&127
            if result.setdefault(key,y)!=y:
                raise ValueError("one key requires two answers")
    return result


def clockless():
    """Return the fixed table (open mask, label) -> (next open mask, new label).

    Compilation uses the finite reference dynamics. Runtime needs no hidden
    state. Every row is followed until a repeated physical+memory state.
    """
    table = {}
    for x,m in zip(START,map(int,INITIAL)):
        seen = {}
        rewrites = 0
        while (x,m) not in seen:
            seen[x,m] = rewrites
            k = (x&127,m)
            q = CHANGE.get(k,m)
            rewrites += q!=m
            x,m = F[x],q
            pair = (x&127,m)
            if table.setdefault(k,pair)!=pair:
                raise ValueError("inconsistent dynamics")
        if rewrites!=seen[x,m] or rewrites>1:
            raise ValueError("rewrites exceed the bound")
    return table


def report(period=None):
    """Minimum frozen alphabet and minimum rewrites with two bits.

    period=None denotes a full clock. An impossible frozen scheme even with
    unlimited memory has frozen_labels=None. The dynamic solution always
    has two bits. Initialization is excluded from the count of rewrites.
    """
    if period is not None and (type(period) is not int or period<1):
        raise ValueError("period must be a positive integer or None")
    count = None if period in (1,2,3,6) else 5 if period in STATIC else 4
    return dict(period=period, frozen_labels=count,
                frozen_bits=None if count is None else (count-1).bit_length(),
                minimum_bits=2, rewrites_two_bits=int(count!=4),
                two_bit_initial_reads=None if count!=4 else 6 if period in (8,9) else 5)


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    assert (TAIL,LOOP,len(START))==(13,2,29)
    assert tuple(F[x] for x in at(14))==at(13)
    assert [(x,F[x]&127) for x in sorted(set(at(1))) if x&127==127]==[
        (127,114),(255,119),(383,122),(511,127)]
    base = set(clashes())
    assert len(base)==91 and all(a!=b for a,b in base)
    d = {a^b for a,b in base}
    forced = (2,4,16,64)
    assert set(forced)<=d and all(a^b in d for a,b in combinations(forced,2))
    assert all(any(((x&mask).bit_count()&1) for mask in (2,20,76)) for x in d)
    assert all((0,y) in base for y in (2,4,8,16,64))
    assert all(edge(64,64^y) in base for y in (2,4,8,16,64))
    assert all(edge(a,b) in base for a,b in combinations((0,2,4,6),2))
    odd = {(4,8),(4,9),(5,8),(5,9)}
    for p in (None,*range(1,15)):
        m = report(p)
        e = set(clashes(p))
        assert base<=e
        if m["frozen_labels"] is None:
            assert any(a==b for a,b in e)
            assert any(a==b for a,b in clashes(p,start=1))
            continue
        if p in STATIC:
            k5 = (0,2,4,6,{4:16,5:64,7:20}[p])
            assert all(edge(a,b) in e for a,b in combinations(k5,2))
            frozen_table(p,codes=STATIC[p])
            if p in (4,5):
                early = clashes(p,start=1)
                assert all(edge(a,b) in early for a,b in combinations(k5,2))
            continue
        if p in (8,9):
            assert len(e)==99
            assert all(edge(a,b) in e for a,b in ((0,64),(4,64),(2,96),(6,96)))
        else:
            assert e==base | (odd if p and p%2 else set())
        frozen_table(p)
    frozen_table(7,start=1,codes=SPECIAL_START)
    print("PASS 29 initial states, tail 13 + period 2, 91 synchronous conflicts")
    print("PASS static labels and lower witnesses P=1..14, full clock, special first step")
    table = clockless()
    assert len(table)==78 and all(table[k][1]==v for k,v in CHANGE.items())
    # Second pass from observable states alone, with hidden reference used only
    # to compare predictions and to certify entry into the physical cycle.
    writes = []
    for u,m in zip(CLOSED,map(int,INITIAL)):
        obs = 127-u
        count = 0
        states = []
        for t in range(TAIL+LOOP+1):
            assert obs==at(t)[CLOSED.index(u)]&127
            states.append((obs,m,count))
            obs,q = table[obs,m]
            count += q!=m
            m = q
        assert states[-1]==states[TAIL]
        writes.append(count)
    assert max(writes)==1 and sum(writes)==12
    forced = {u for u,v in clashes(1) if u==v}
    assert forced=={2,6,8,9,16,17,20,34,48,64,65}
    for u in (10,16,66,72):
        assert (u in forced)==(u==16)
    # If all three other trajectories stay static, their labels are
    # distinct. The path from 16 has to change just after t=3. Both
    # halves then clash with every one of the three static labels.
    def obs(u,t):
        return at(t)[CLOSED.index(u)] & 127
    def bad(u,t,v,s):
        return obs(u,t)==obs(v,s) and obs(u,t+1)!=obs(v,s+1)
    assert bad(10,4,66,5) and bad(10,3,72,3) and bad(66,2,72,2)
    assert bad(16,1,16,4) and bad(16,3,16,6)
    assert bad(16,0,10,2) and bad(16,3,66,2) and bad(16,3,72,2)
    assert bad(16,5,10,3) and bad(16,6,66,2) and bad(16,6,72,2)
    assert len(CLOSED)==29 and all(writes[CLOSED.index(u)]==1 for u in forced)
    print("PASS clockless policy:",len(table),"keys,",len(CHANGE),"rewrite rules,",
          sum(writes),"of 29 starts rewrite once, remaining starts never rewrite")


if __name__=='__main__':
    main()
