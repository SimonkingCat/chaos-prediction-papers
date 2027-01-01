"""Independent R86 audit with raw truth tables and the R81 reverse catalogue.

Python 3.10+, no third-party packages. The physical transition table, set of
initial shocks, and individual immediate prices are shared with R81.
"""
from functools import cache
from itertools import combinations
from math import inf
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "decision"))
from cuts import verify_catalog
from reverse import reverse
from snapshot import START, F, V

if not __debug__:
    raise RuntimeError("run without -O")

# The seven possible observations are 001,...,111.  No assignment of three
# initial sensors can have all three off.  We still enumerate *all eight*
# entries of each wire's truth table, including the physically unused 000.
PROFILES = range(1, 8)
ERRORS = (*range(10), inf)
GATES = (0, 1, 2, 3, inf)


@cache
def outputs(a, b):
    # A mask has bit i set exactly when the wire is high on profile i.
    return {sum(((lut >> (((a >> i) & 1) + 2 * ((b >> i) & 1))) & 1) << i
                for i in range(8)) for lut in range(16)}


def fibres(lines):
    # Permutations and complements of the output lines preserve the fibres.
    return tuple(sorted({tuple(j for j in PROFILES
                               if all((line >> i ^ line >> j) & 1 == 0
                                      for line in lines))
                         for i in PROFILES}))


def partitions():
    # Each wire may be inverted for free. Represent its class by the truth
    # table with a zero at 000. All 16 LUTs are tried, so free inversions of
    # either input are already included. A constant input or using one wire
    # twice creates only a constant, copy or complement. Omit these gates.
    base = frozenset(sum(((i >> k) & 1) << i for i in range(8)) for k in range(3))
    pools = {base}
    result = {}
    for g in range(4):
        # Enumerate output lines from the SAME circuit pool. Unused outputs
        # are zero padded. The receiver may decode any subset of codewords.
        fibres_up_to_width = {0: {fibres(())}}
        for b in (1, 2, 3):
            lines = {tuple(sorted(out)) for q in pools for out in combinations(q, b)}
            fibres_up_to_width[b] = fibres_up_to_width[b-1] | {fibres(out) for out in lines}
        for m in PROFILES:
            width = (m-1).bit_length()
            result[g, m] = {p for p in fibres_up_to_width[width] if len(p) <= m}
        if g < 3:
            pools |= {q | {z} for q in pools for a, b in combinations(q, 2)
                      for z in outputs(a, b) if z and z & 1 == 0}
    # Unlimited computation: independently generate all set partitions by
    # extending the next profile into any old block or one new block.
    parts = {()}
    for j in PROFILES:
        parts = {p[:i] + ((p[i] if i < len(p) else ()) + (j,),) + p[i+1:]
                 for p in parts for i in range(len(p)+1)}
    assert len(parts) == 877
    for m in PROFILES:
        result[inf, m] = {p for p in parts if len(p) <= m}
        assert (result[0, m] <= result[1, m] <= result[2, m] <=
                result[3, m] <= result[inf, m])
    # The only binary partition still missing at three gates is majority.
    # It is achieved by the four displayed binary gates on the raw lines.
    a, b, c = sorted(base)
    majority = fibres(((a & b) | ((a | b) & c),))
    assert majority == ((1, 2, 4), (3, 5, 6, 7))
    assert result[inf, 2] - result[3, 2] == {majority}
    return result


@cache
def _audit():
    catalog = reverse()
    verify_catalog(catalog)
    assert len(catalog) == 622
    covers = sorted((c, mask) for mask, (c, w) in catalog.items())
    families = partitions()

    @cache
    def fees(group):
        # Test membership in all successful initial-state masks in increasing
        # price order. A single word, possibly with internal waits, must
        # work for every member of the fibre at the same time.
        targets = group
        values = []
        for t in range(3):
            mask = sum(1 << x for x in set(targets))
            values.append(next((cost for cost, ok in covers
                                if mask & ok == mask), inf))
            targets = tuple(F[x] for x in targets)
        return tuple(values)

    # Costs relevant to the quote are even. Between successive integers
    # the admissible messages therefore do not change. The midpoint of
    # [0,18] covers all quotes at E=9. No delay t>=3 works even with full
    # information (508 is a particular initial state, missing groups 1,2).
    assert {V[x] for x in START} == {0, 2, 4, 6, 8, 10, 12, 14, 18}
    assert 508 in START and V[F[F[F[508]]]] == inf
    answer = {(g, m, e, t): inf for g, m in families
              for e in ERRORS for t in range(3)}
    local = {}
    for triple in combinations(range(7), 3):
        records = {x: sum(((x >> k) & 1) << i for i, k in enumerate(triple))
                   for x in START}
        assert set(records.values()) == set(PROFILES)
        stats = {}
        for size in PROFILES:
            for block in combinations(PROFILES, size):
                group = tuple(x for x in START if records[x] in block)
                quotes = [V[x] for x in group]
                stats[block] = (max(quotes)-min(quotes), *fees(group))
        # The report and the rescue word are unrestricted and independent
        # once a message is known. The quote condition is diameter <= 2E
        # evaluated on the original group even after a forced delay.
        points = {p: tuple(map(max, zip(*(stats[block] for block in p))))
                  for p in families[inf, 7]}
        best = dict.fromkeys(answer, inf)
        for (g, m), family in families.items():
            for p in family:
                spread, *costs = points[p]
                for t, cost in enumerate(costs):
                    k = (g, m, spread//2, t)
                    best[k] = min(best[k], cost)
            for e in ERRORS[1:]:
                for t in range(3):
                    k = (g, m, e, t)
                    lo = 9 if e == inf else e-1
                    best[k] = min(best[k], best[g, m, lo, t])
        local[''.join(str(i+1) for i in triple)] = best
        for k, cost in best.items():
            answer[k] = min(answer[k], cost)
    assert len(local) == 35
    assert (local['346'][3, 2, 6, 0], local['346'][inf, 2, 6, 0]) == (30, 28)
    assert (local['457'][2, 2, 7, 2], local['457'][3, 2, 7, 2]) == (inf, 60)
    # Minimal uniform gate count over all errors and delays, with sensor
    # placement optimized independently at each budget.
    saturation = tuple(min(g for g in GATES if all(
        answer[g, m, e, t] == answer[inf, m, e, t]
        for e in ERRORS for t in range(3))) for m in PROFILES)
    assert saturation == (0, 2, 3, 2, 2, 1, 0)
    assert (answer[2, 3, 9, 1], answer[3, 3, 9, 1]) == (26, 24)
    return answer, {k: len(v) for k, v in families.items()}, local


def by_capacity():
    """Global minimum fees indexed by (gates, message count cap, E, delay)."""
    return _audit()[0].copy()


def fixed_sites(sites):
    """Same indexing, restricting placement to e.g. '346'."""
    return _audit()[2][sites].copy()


def evaluate(extra=False):
    """Return (fees, counts) for b=1,2. extra=True caps two-bit output at 3 labels."""
    table, counts, _ = _audit()
    capacities = {1: 2, 2: 3 if extra else 4}
    answer = {(g, b, e, t): table[g, m, e, t] for b, m in capacities.items()
              for g in GATES for e in ERRORS for t in range(3)}
    sizes = {(g, b): counts[g, m] for g in GATES for b, m in capacities.items()}
    return answer, sizes


def main():
    table, counts, _ = _audit()
    print("R86 reverse audit. Gate order 0,1,2,3,unrestricted.")
    for m in PROFILES:
        print("labels", m, "partitions", *(counts[g, m] for g in GATES))
        for g in GATES:
            # Print only actual changes, including the first feasible point.
            changes = [[(e, table[g, m, e, t]) for e in range(10)
                        if table[g, m, e, t] < table.get((g, m, e-1, t), inf)]
                       for t in range(3)]
            print("gates", g, "changes (E,fee) by wait 0/1/2", *changes)
    print("PASS 35 placements. Uniform saturation at 0,2,3,2,2,1,0 gates.")


if __name__ == '__main__':
    main()
