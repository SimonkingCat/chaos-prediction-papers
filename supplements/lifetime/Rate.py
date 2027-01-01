"""R90. Exact small finite observers. Only the Python standard library.

Rows are sequences of (visible symbol, required answer, successor index).
Each initial set represents one possible initial signal to the encoder.
Period None in levels means an unrestricted clock. A fixed period in solve
applies from date 0. All searches are exact, not intended for large tables.
"""
from collections import deque
from fractions import Fraction
from functools import cache
from itertools import product, combinations
from math import isqrt


def _positive(k):
    if type(k) is not int or k <= 0:
        raise ValueError("expected a positive integer")
    return k


def _rows(rows):
    r = tuple(tuple(tuple(e) for e in row) for row in rows)
    if (not r or any(not row for row in r)
            or any(len(e) != 3 or any(type(z) is not int or z < 0 for z in e)
                   or e[2] >= len(r) for row in r for e in row)):
        raise ValueError("nonempty rows of nonnegative (observation, answer, successor)")
    return r


def _starts(rows, initial):
    init = tuple(frozenset(h) for h in initial)
    if not init or any(not h or any(type(x) is not int or not 0 <= x < len(rows)
                                   for x in h) for h in init):
        raise ValueError("invalid initial class")
    return init


def _words(length, labels, used=0):
    """Restricted growth strings. Only the names already in use are distinguished."""
    if length == 0:
        yield ()
    else:
        for m in range(min(used+1, labels)):
            for tail in _words(length-1, labels, max(m+1, used)):
                yield (m,) + tail


def _minimum(graph):
    """Reachable graph, rows list (destination, change). Return rate and potential."""
    n = len(graph)
    if not n or not all(graph):
        raise ValueError("need a total graph")

    def test(r):
        p, q = r.numerator, r.denominator
        h = [0]*n
        for _ in range(n):
            fresh = [max(h[x], max(q*w-p+h[y] for y,w in row))
                     for x,row in enumerate(graph)]
            if fresh == h:
                return h
            h = fresh
        return None

    pool = sorted({Fraction(p,q) for q in range(1,n+1) for p in range(q+1)})
    lo, hi = -1, len(pool)-1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(pool[mid]) is None:
            lo = mid
        else:
            hi = mid
    r = pool[hi]
    h = test(r)
    assert h is not None
    # Any directed circuit of tight inequalities attains the rate.
    tight = [[y for y,w in row if r.denominator*w+h[y] == r.numerator+h[x]]
             for x,row in enumerate(graph)]
    alive = set(range(n))
    while True:
        new = {x for x in alive if any(y in alive for y in tight[x])}
        assert new
        if new == alive:
            break
        alive = new
    s = min(alive)
    path = []
    while s not in path:
        path.append(s)
        s = next(y for y in tight[s] if y in alive)
    return r, h, path[path.index(s):]


def solve(rows, initial, labels, period=1):
    """Lexicographic optimum (rate, global write bound when rate=0), or None."""
    R = _rows(rows)
    I = _starts(R,initial)
    P = _positive(period)
    K = _positive(labels)
    best, data = None, None
    for m0 in _words(len(I),K):
        starts = sorted({(x,m,0) for h,m in zip(I,m0) for x in h})
        stack = [({},max(m0)+1)]
        while stack:
            table, used = stack.pop()
            graph = {}
            out = {}
            Q = deque(starts)
            clash = False
            while Q and not clash:
                x,m,p = v = Q.popleft()
                if v in graph:
                    continue
                graph[v] = set()
                for o,a,y in R[x]:
                    key = p,m,o
                    if out.setdefault(key,a) != a:
                        clash = True
                        break
                    if key in table:
                        z = y,table[key],(p+1)%P
                        graph[v].add(z)
                        if z not in graph:
                            Q.append(z)
            if clash:
                continue
            move = next((k for k in out if k not in table),None)
            if move is not None:
                for m2 in range(min(used+1,K)-1,-1,-1):
                    stack.append(({**table,move:m2},max(used,m2+1)))
                continue
            index = {v:i for i,v in enumerate(graph)}
            arr = [[(index[z], int(z[1]!=v[1])) for z in sorted(graph[v])] for v in graph]
            r,h,cycle = _minimum(arr)
            total = max(h[index[s]] for s in starts) if not r else None
            val = r,total
            if best is None or val < best:
                best = val
                data = dict(numerator=r.numerator,denominator=r.denominator,
                            bound=total,initial=list(m0),
                            table=[[*key,out[key],m] for key,m in sorted(table.items())],
                            vertices=[list(v) for v in graph],potential=h,cycle=cycle)
                if val == (0,0):
                    return data
    return data


def _post(R,S):
    out, successors = {},{}
    for x in S:
        for o,a,y in R[x]:
            if out.setdefault(o,a) != a:
                return None
            successors.setdefault(o,set()).add(y)
    return {o:frozenset(v) for o,v in successors.items()}


def _all(n):
    return [frozenset(j for j in range(n) if z>>j&1) for z in range(1,1<<n)]


def levels(rows, period=1):
    """Min writes with unbounded label supply (fixed P); relative reset ranks
    with a full clock (period=None). Returns {frozenset(states):rank}. A missing
    nonempty set has no bounded protocol. All initial signal classes must pass.
    """
    R = _rows(rows)
    pools = _all(len(R))
    nxt = {s:_post(R,s) for s in pools}
    safe = [s for s in pools if nxt[s] is not None]
    good = {}
    for h in range(len(pools)):
        if period is None:
            # Edges allow paying a previous-rank exit, otherwise require
            # inclusion in the next set. Empty tail means all outputs exit.
            options = {}
            for s in safe:
                need = set().union(*(t for t in nxt[s].values() if t not in good))
                options[s] = [t for t in safe if need<=t] if need else [s]
            alive = set(safe)
            while True:
                new = {s for s in alive if any(t in alive for t in options[s])}
                if new == alive:
                    break
                alive = new
            add = {s for s in pools if any(s<=t for t in alive)}
        else:
            p = _positive(period)
            add = set()
            # Rotating phase names preserves the budget test.
            for env in product([frozenset(),*safe],repeat=p):
                if all(t<=env[(i+1)%p] or t in good for i,s in enumerate(env)
                       if s for t in nxt[s].values()):
                    add.update(s for s in pools if any(s<=t for t in env))
        if not add.difference(good):
            break
        for s in add:
            good.setdefault(s,h)
    return good


def full_bounded(rows,initial,labels):
    """Find an ultimately periodic witness with uniformly bounded writes or None.

    This finite closure may be very large. Relation triples (i,j,w) carry
    path existence with flag w = at least one change on that path.
    """
    R = _rows(rows)
    I = _starts(R,initial)
    K = _positive(labels)

    @cache
    def arcs(S):
        keys = {}
        for v in sorted(S):
            x,m = divmod(v,K)
            for o,a,y in R[x]:
                if keys.setdefault((m,o),a) != a:
                    return ()
        ans = []
        for choice in product(range(K),repeat=len(keys)):
            policy = dict(zip(keys,choice))
            edges = set()
            for v in sorted(S):
                x,m = divmod(v,K)
                for o,_,y in R[x]:
                    tag = policy[m,o]
                    edges.add((v,y*K+tag,int(tag!=m)))
            dest = frozenset(j for _,j,_ in edges)
            ans.append((dest,frozenset(edges),tuple((m,o,keys[m,o],tag)
                        for (m,o),tag in policy.items())))
        return tuple(ans)

    def conservative(H,U):
        # Reject a positive-flag edge on any cycle; U includes zero and
        # positive parallel edges if both types of paths exist.
        d = {x:0 for x in H}
        for _ in H:
            d1 = d.copy()
            for x,y,w in U:
                d1[x] = max(d1[x],w+d[y])
            if d == d1:
                return True
            d = d1
        return False

    def tail(H):
        identity = frozenset((v,v,0) for v in H)
        todo = deque([(H,identity,())])
        seen = {identity}
        while todo:
            S,U,path = todo.popleft()
            for Z,W,table in arcs(S):
                joined = frozenset((x,z,p|q) for x,y,p in U for yy,z,q in W if y==yy)
                if Z == H and conservative(H,joined):
                    return path+(table,)
                if joined not in seen:
                    todo.append((Z,joined,path+(table,)))
                    seen.add(joined)
        return None

    todo = deque((frozenset(x*K+m for g,m in zip(I,m0) for x in g),m0,())
                 for m0 in _words(len(I),K))
    seen = set()
    while todo:
        S,m0,path = todo.popleft()
        if S in seen:
            continue
        seen.add(S)
        loop = tail(S)
        if loop is not None:
            return dict(initial=m0,prefix=path,period=loop,
                        bound=len(path)+(len(S)-1)*len(loop))
        for Z,_,table in arcs(S):
            if Z not in seen:
                todo.append((Z,m0,path+(table,)))
    return None


def full_cap(rows,initial,labels,cap):
    """Return a prefix and nonempty loop using at most cap writes, or None."""
    R = _rows(rows)
    I = _starts(R,initial)
    K = _positive(labels)
    if type(cap) is not int or cap < 0:
        raise ValueError("nonnegative integer cap required")

    def steps(costs):
        keys = {}
        for v,_ in costs:
            x,m = divmod(v,K)
            for o,a,y in R[x]:
                if keys.setdefault((m,o),a) != a:
                    return
        for choice in product(range(K),repeat=len(keys)):
            policy = dict(zip(keys,choice))
            dest = {}
            for v,c in costs:
                x,m = divmod(v,K)
                for o,_,y in R[x]:
                    m2 = policy[m,o]
                    u = y*K+m2
                    dest[u] = max(dest.get(u,0),c+int(m2!=m))
            if max(dest.values()) <= cap:
                yield (tuple(sorted(dest.items())),
                       tuple((m,o,keys[m,o],tag) for (m,o),tag in policy.items()))

    closed = set()
    for m0 in _words(len(I),K):
        state = tuple(sorted({(x*K+m,0) for g,m in zip(I,m0) for x in g}))
        if state in closed:
            continue
        # On-stack recurrence supplies the exact loop boundaries. A completed
        # vertex cannot reach an infinite path and may be discarded forever.
        stack = [(state,steps(state))]
        pos = {state:0}
        tables = []
        while stack:
            s,adj = stack[-1]
            edge = next(adj,None)
            if edge is None:
                closed.add(s)
                stack.pop()
                del pos[s]
                if tables:
                    tables.pop()
                continue
            z,table = edge
            if z in closed:
                continue
            if z in pos:
                p = pos[z]
                return dict(initial=m0,prefix=tuple(tables[:p]),
                            period=tuple(tables[p:]+[table]),bound=cap)
            tables.append(table)
            pos[z] = len(stack)
            stack.append((z,steps(z)))
    return None


def full_minimum(rows,initial,labels):
    """Minimum uniform cap for a full clock, or None if none is finite."""
    R = _rows(rows)
    I = _starts(R,initial)
    best = full_bounded(R,I,labels)
    if best is None:
        return None
    lo,hi = -1,best["bound"]
    while hi-lo>1:
        mid = (lo+hi)//2
        witness = full_cap(R,I,labels,mid)
        if witness is None:
            lo = mid
        else:
            best = witness
            hi = mid
    return best


def example():
    """Ten-state example. Indices X0, X1, X2, U0, U1, E0, E1, B0, B1, sink."""
    rows = [[(0,0,i)] for i in range(3)] + [[] for _ in range(7)]
    rows[9].append((5,0,9))
    for i in range(2):
        rows[i] += [(0,0,7+i),(1,0,5+(1-i))]
        rows[3+i].append((2+i,0,3+(1-i)))
        rows[5+i].append((4,0,9))
        rows[7+i].append((1,0,7+(1-i)))
    forbidden = list(combinations(range(3),2))
    for i in range(2):
        forbidden.extend([(3+i,1-i),(5+i,1-i),(3+i,5+i)])
    for o,(x,y) in enumerate(forbidden,6):
        rows[x].append((o,0,9))
        rows[y].append((o,1,9))
    return rows,[[i] for i in range(5)]


def _policy(m,o,t,pulse):
    """Reconstruct visible challenge answer and next tag from m,o,t alone.
    pulse(t,i) may be any Bool schedule, or None for the four-label policy.
    """
    def tag(x,t):
        if x<=2:
            return x
        i=(x-3)%2
        if pulse is None:
            return 3 if x in (3,4) else 2
        return i if bool(pulse(t,i)) == (x in (3,4)) else 2
    if o==1:
        return 0, (2 if m==2 else tag(5+1-m,t+1))
    if o in (2,3):
        return 0,tag(3+3-o,t+1)
    if o<6:
        return 0,m
    answer = [a for x,row in enumerate(_EXAMPLE) if x<=6 and tag(x,t)==m
              for j,a,_ in row if o==j]
    assert len(answer)==1
    return answer[0],m


_EXAMPLE = example()[0]


def track(horizon=100, period=None, labels=3):
    """Worst cumulative writes of an explicit ten-state policy over all paths.
    labels=3 uses square pulses or a pulse every period. labels>=4 never pulses.
    """
    T = _positive(horizon)
    if period is not None:
        _positive(period)
    if type(labels) is not int or labels<3:
        raise ValueError("at least three labels required")
    pulse = ((lambda t,i:isqrt(t)**2==t) if period is None else
             (lambda t,i:t%period==0 and (i==0 or period%2==0))) if labels==3 else None
    states = {(i,i):0 for i in range(3)}
    for i in range(2):
        states[3+i,(3 if labels>=4 else i if pulse(0,i) else 2)]=0
    for t in range(T):
        nxt = {}
        for (x,m),cost in states.items():
            for o,a,y in _EXAMPLE[x]:
                pred,m2 = _policy(m,o,t,pulse)
                if pred!=a:
                    raise RuntimeError("invalid transducer")
                dst=y,m2
                nxt[dst]=max(nxt.get(dst,0),cost+int(m2!=m))
        states=nxt
    return max(states.values())


def price(period=None,labels=3):
    """Exact asymptotic price and boundedness for the ten-state example."""
    if type(labels) is not int or labels<3:
        raise ValueError("need three labels")
    if period is not None:
        _positive(period)
    if labels>=4:
        return dict(numerator=0,denominator=1,bound=1)
    if period is None:
        return dict(numerator=0,denominator=1,bound=None)
    return dict(numerator=1,denominator=period if period%2 else period//2,bound=None)


def _det_rate(edges):
    """Small graphs. Expand det(I-z A(u)) by occupied columns."""
    terms = {(0,0,0):1}
    for x,row in enumerate(edges):
        nxt = {}
        entries = [(x,0,0)] + [(y,1,w) for y,w in row]
        for (cols,d,k),c in terms.items():
            for y,is_edge,w in entries:
                if cols & (1<<y):
                    continue
                r = cols | (1<<y), d+is_edge, k+w
                parity = is_edge + bin(cols>>(y+1)).count("1")
                nxt[r] = nxt.get(r,0) + (-c if parity%2 else c)
        terms = {r:c for r,c in nxt.items() if c}
    return max(Fraction(k,d) for _,d,k in terms if d)


def _brute(edges):
    """Independent enumeration of all simple directed cycles."""
    def paths(start,v,seen,w):
        for u,k in edges[v]:
            if u==start:
                yield Fraction(w+k,len(seen))
            if u not in seen:
                yield from paths(start,u,seen|{u},w+k)
    return max(a for x in range(len(edges)) for a in paths(x,x,{x},0))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    from random import Random
    rng = Random(90)
    for n in range(1,8):
        for _ in range(40):
            edges = [[(rng.randrange(n),rng.randrange(2))
                      for _ in range(rng.randint(1,3))] for _ in range(n)]
            r,h,c = _minimum(edges)
            assert r==_brute(edges)==_det_rate(edges)
            assert all(r.denominator*w+h[y] <= r.numerator+h[x]
                       for x,row in enumerate(edges) for y,w in row)
            assert all(any(z==y and r.denominator*w+h[y]==r.numerator+h[x]
                           for z,w in edges[x]) for x,y in zip(c,c[1:]+c[:1]))
    print("PASS 280 finite graphs, exact means, potentials and tight cycles")

    alt = [[(0,0,1)],[(0,1,0)]]
    for p in range(1,7):
        answer=solve(alt,[[0]],2,p)
        assert answer["numerator"]==p%2
        assert answer["denominator"]==(p if p%2 else 1)
        assert bool(levels(alt,p))==(p%2==0)
    assert solve(alt,[[0]],1,1) is None
    assert len(full_bounded(alt,[[0]],1)["period"])==2
    assert full_bounded(alt,[[0,1]],5) is None
    assert levels(alt,None)=={frozenset((i,)):0 for i in range(2)}
    # The two possibilities after the first step have conflicting answers.
    once = [[(0,0,1),(1,0,2)],[(0,0,1)],[(0,1,2)]]
    assert full_cap(once,[[0]],2,0) is None
    assert full_minimum(once,[[0]],2)["bound"]==1
    assert full_minimum(once,[[0]],1) is None
    assert full_minimum(alt,[[0]],1)["bound"]==0
    # Every two-state graph with one display and one required bit per state,
    # nonempty successor sets and any single initial class.
    seen=0
    for outputs in product(range(2),repeat=2):
        for successors in product(_all(2),repeat=2):
            R=[[(0,a,y) for y in sorted(row)] for a,row in zip(outputs,successors)]
            limited,free=levels(R,1),levels(R,None)
            for s in _all(2):
                seen+=1
                fixed=solve(R,[s],3)
                unclocked=bool(fixed is not None and fixed["bound"] is not None)
                assert unclocked == (s in limited)
                sol=full_minimum(R,[s],2)
                assert (sol is not None)==(s in free)
                assert (full_cap(R,[s],2,1) is not None)==(s in free)
                if sol is not None:
                    assert sol["bound"]==0
                if unclocked:
                    assert fixed["bound"]==limited[s]
    print("PASS",seen,"two-state threshold comparisons and six alternating clocks")

    for p in range(1,33):
        r=price(p)
        cost=track(8*p,p)
        assert abs(cost-8*p//r["denominator"])<=2*p
        # Only the two U tracks produce changes indefinitely for the pulse plan.
        nums=[]
        for side in (0,1):
            tags=[]
            for t in range(2*p+1):
                i=(side+t)%2
                tags.append(i if t%p==0 and (i==0 or p%2==0) else 2)
            nums.append(sum(x!=y for x,y in zip(tags,tags[1:])))
        assert max(nums)*r["denominator"]==2*p
    counts=[track(t) for t in (25,100,400,1600,10000)]
    assert counts==[9,19,39,79,199] and track(100,labels=4)==1
    print("PASS ten-state pulse policies, 32 periods, square schedule",counts)


if __name__ == "__main__":
    main()
