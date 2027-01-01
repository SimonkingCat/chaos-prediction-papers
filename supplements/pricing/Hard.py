"""R91. Separate worst write-rate ceiling for clockless deterministic trees."""
from fractions import Fraction

if __package__:
    from .Price import A, B, SINGLE, JOINT, reachable, cycles, label, inspect
else:
    from Price import A, B, SINGLE, JOINT, reachable, cycles, label, inspect


def plan(k, beta):
    """Return optimal reads and a cycle (m,h,p). None means no cycle needed."""
    beta = Fraction(beta)
    if not isinstance(k, int) or k < 4 or beta < 0:
        raise ValueError("Expected at least four labels and a nonnegative ceiling.")
    if k == 4:
        return (Fraction(7) if beta >= 1 else None), None
    best, chosen = Fraction(7), None
    for m in range(1, k - 3):
        h = min(m, int((2*beta - 1)*m))
        if h < 1:
            continue
        p = min(h, k - m - 4)
        cost = 7 - Fraction(h + p, 2*m)
        if cost < best:
            best, chosen = cost, (m, h, p)
    if chosen is not None:
        m, h, p = chosen
        assert h <= p+1 and m+h <= 2*m*beta and m+p+4 <= k
    return best, chosen


def read_limit(k, beta):
    return plan(k, beta)[0]


def verify(menu, m=2, h=1, p=0, *, verbose=True):
    """Certify both finite-horizon bounds for the constructive cycle."""
    assert 1 <= h <= m and 0 <= p <= h <= p+1
    graph = reachable(menu)
    if verbose:
        cycles(graph)
    # One ordinary A label (2), m-1 copies, p dedicated B labels,
    # at most one B on label 3, all other B sharing their paired A.
    aa = [2] + list(range(5, m+4))
    bb = list(range(m+4, m+4+p)) + [3]*(h-p) + aa[h:]
    assert len(set(aa) | set(bb) | set(range(5))) == m+4+p
    on_B = dict(zip(aa, bb, strict=True))
    on_A = dict(zip(bb, aa[1:]+aa[:1], strict=True))

    def transcript(t, obs):
        if t >= m+4:
            return t, 122, obs & 122
        if t >= 5:
            return t, 127, obs
        return inspect(t, obs, 5)

    def successor(t, y):
        if y == B and t in on_B:
            return on_B[t]
        if y == A and t in on_A:
            return on_A[t]
        return label(y, 5)

    period = [s for pair in zip(aa, bb) for s in zip((A, B), pair)]
    states = {(x, label(x, 5)) for x in graph} | set(period)
    edges = {s: set() for s in states}
    table = {}
    for x, t in sorted(states):
        for obs, y in graph[x].items():
            key = transcript(t, obs)
            z = successor(t, y)
            output = y & 127, z
            assert table.setdefault(key, output) == output
            assert (y, z) in states
            edges[x, t].add(((y, z), key[1].bit_count(), int(t != z)))

    x, t = 511 + 512, 3
    for mask in [0, 4]:
        y = graph[x][(x & 127) & ~mask]
        x, t = y, successor(t, y)
    assert (x, t) in period
    reads, writes = 0, 0
    for i, (x, t) in enumerate(period):
        obs = x & 127
        y = graph[x][obs]
        z = successor(t, y)
        assert (y, z) == period[(i+1) % (2*m)]
        reads += transcript(t, obs)[1].bit_count()
        writes += int(t != z)
    assert (reads, writes) == (14*m-h-p, m+h)

    # Two independent finite-horizon certificates using the same controller.
    # Each edge has 2m*fee - numerator <= potential(source)-potential(dest).
    bounds = []
    for index, numerator in [(1, reads), (2, writes)]:
        potential = dict.fromkeys(states, 0)
        for _ in range(len(states)):
            updated = {s: max(0, max(2*m*e[index] - numerator + potential[e[0]]
                                     for e in edges[s])) for s in states}
            if updated == potential:
                break
            potential = updated
        else:
            raise AssertionError("Excess cost failed to stabilize.")
        for s in states:
            assert potential[s] >= 0
            assert all(2*m*e[index] + potential[e[0]] <= numerator + potential[s]
                       for e in edges[s])
        bounds.append(max(potential[s] for s in states if s[0] >= 512))
    if verbose:
        print(len(menu), "options,", len(table), "transcripts,",
              f"{2*m}R <= {reads}T + {bounds[0]}, {2*m}W <= {writes}T + {bounds[1]}")
    return tuple(bounds)


if __name__ == "__main__":
    for family in [SINGLE, JOINT]:
        assert verify(family) == (13, 10)
        cases = set()
        for k in range(5, 13):
            for j in range(1, k-3):
                for h in range(j+1):
                    beta = Fraction(j+h, 2*j)
                    best, chosen = plan(k, beta)
                    assert best == min([Fraction(7)] + [
                        7 - Fraction(u + min(u, k-4-m), 2*m)
                        for m in range(1, k-3) for u in range(1, m+1)
                        if m+u <= beta*2*m])
                    if chosen:
                        cases.add(chosen)
        for case in sorted(cases):
            verify(family, *case, verbose=False)
        print("PASS", len(cases), "distinct selected cycles across K=5..12")
    for beta in ["0", "7/10", "3/4", "9/10", "1"]:
        print("write ceiling", beta, "K=4,5,6,7:", *[read_limit(k, beta) for k in (4,5,6,7)])
