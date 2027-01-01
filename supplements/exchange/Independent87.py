"""R87 independent exhaustive check, Python 3.10+, standard library only.

Each 3-bit observation is a row i in 0..7. A table's bit i is its value
on row i. An instance (X, Y) has allowed rows X != 0 and target 1 on
Y ⊆ X. All 3**8 - 1 instances are checked. No probability model.

Every circuit, decoder or query tree extends to the whole cube. Conversely
a design on any total extension of Y works on X. Therefore minimize over
all extensions, *separately* for each resource. In particular the extension
minimizing gates need not be the one minimizing query depth.
"""
from collections import Counter
from functools import cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("run without -O")

ALL = 255
RAW = tuple(sum(1 << row for row in range(8) if row & (1 << j)) for j in range(3))


@cache
def gates(a, b):
    """All 16 Boolean LUTs, by unions of the four disjoint input cells."""
    results = {0}
    for x in (a, a ^ ALL):
        for y in (b, b ^ ALL):
            cell = x & y
            results |= {t | cell for t in results}
    return tuple(sorted(results))


def sender():
    """Exact sender gate counts on the full cube for one and two code bits.

    Enumerate ordered instructions, without assuming read-once formulas.
    Free inversion lets each *internal* wire use the representative that is
    zero on row 0. Constants, repeated operands or duplicate results add
    no useful wire and can be dropped. Swapping LUT arguments just changes
    the LUT. Arbitrary fan-out permits using any earlier wire again.
    """
    one = {mask: 0 for a in (0, *RAW) for mask in (a, a ^ ALL)}
    two = one.copy()
    programs = [RAW]
    # A two-bit decoder is exactly one arbitrary binary truth table. For
    # each program, try every pair of its wires, even when one or both are
    # raw inputs, and all decoders. Charging for that same LUT also covers
    # every nontrivial one-bit circuit ending in a gate. Four gates suffice
    # for all 256 targets, as checked by the coverage assertion below.
    for used in range(4):
        following = []
        for wires in programs:
            results = set()
            for a, b in combinations(wires, 2):
                results.update(gates(a, b))
            for t in results:
                two.setdefault(t, used)
                one.setdefault(t, used + 1)
                if used < 3 and t != 0 and t & 1 == 0 and t not in wires:
                    following.append((*wires, t))
        programs = following
    assert set(one) == set(two) == set(range(256))
    return one, two


def future():
    """Depth on the full cube, with no hint or one optimally chosen raw bit.

    At depth zero the leaf is a constant. Each next tree chooses one root
    coordinate and two arbitrary shallower trees (they may have different
    next queries). For a free stored coordinate fix j *before* seeing the
    input. Join two trees after seeing its value, paying no root cost.
    Repeated tests are harmless and never required.
    """
    no_hint = {0: 0, ALL: 0}
    stored = [{} for _ in RAW]
    reachable = set(no_hint)
    for depth in range(3):
        following = set()
        for j, x in enumerate(RAW):
            branch = {(a & x) | (b & (ALL ^ x)) for a in reachable for b in reachable}
            for t in branch:
                stored[j].setdefault(t, depth)
            following.update(branch)
        for t in following:
            no_hint.setdefault(t, depth + 1)
        reachable = following
    assert len(no_hint) == 256 and all(len(s) == 256 for s in stored)
    return no_hint, {t: min(s[t] for s in stored) for t in no_hint}


def independent():
    """Return {(X, Y): (g1, g2, g3, d0, dRaw)}, masks as in the module docstring.

    g_b counts sender gates at fixed width b with free decoding. Three bits
    transmit the raw input unchanged. dRaw counts *remaining* worst-case
    adaptive coordinate queries after storing one fixed raw coordinate.
    """
    one, two = sender()
    no_hint, stored = future()
    total = [(one[t], two[t], 0, no_hint[t], stored[t]) for t in range(256)]
    answer = {}
    for domain in range(1, 256):
        extensions = {}
        for t, resources in enumerate(total):
            extensions.setdefault(t & domain, []).append(resources)
        for y, candidates in extensions.items():
            costs = tuple(map(min, zip(*candidates)))
            g1, g2, g3, d0, d_raw = costs
            assert g2 == max(0, g1 - 1) and g3 == 0
            assert d_raw == max(0, d0 - 1)
            answer[domain, y] = costs
    assert len(answer) == 3**8 - 1
    return answer


def main():
    answer = independent()
    for name, rows in (("full", [v for (x, y), v in answer.items() if x == ALL]),
                       ("all", list(answer.values()))):
        print(name, len(rows), "counts indexed by cost starting at zero")
        for label, values in zip(("g1", "g2", "g3", "d0", "dRaw"), zip(*rows)):
            histogram = Counter(values)
            print(label, *(histogram[k] for k in range(max(values) + 1)))
    assert answer[ALL, 0xE8] == (4, 3, 0, 3, 2)  # majority
    assert answer[ALL, 0x96] == (2, 1, 0, 3, 2)  # parity
    assert answer[0x81, 0x80] == (0, 0, 0, 1, 0)  # three identical bits
    print("PASS independent extension audit of all 6560 partial Boolean tables")


if __name__ == "__main__":
    main()
