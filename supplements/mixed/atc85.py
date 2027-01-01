"""Compare weighted vertex links with the coefficients of -z D'(z)/D(z)."""
from collections import Counter
from itertools import combinations, permutations
from math import prod


def polynomial(degrees, length):
    """D = det(I-zT), T_ij = (1+|i-j|) X_j. Keys are sorted monomials."""
    alphabet = sorted(set(degrees))
    terms = []
    for k in range(1, len(alphabet)+1):
        for s in combinations(alphabet, k):
            coeff = 0
            for p in permutations(s):
                inv = sum(x > y for j, y in enumerate(p) for x in p[:j])
                coeff += (-1)**(inv+k)*prod(1+abs(int(x)-int(y)) for x, y in zip(s, p))
            if coeff:
                terms.append((''.join(s), coeff))
    traces = [Counter()]
    for n in range(1, length+1):
        row = Counter()
        for s, v in terms:
            if len(s) == n:
                row[s] -= n*v
            elif len(s) < n:
                for t, a in traces[n-len(s)].items():
                    row[''.join(sorted(s+t))] -= v*a
        traces.append(row)
    assert min(traces[-1].values()) > 0
    return {k: v for k, v in traces[-1].items() if Counter(k) <= Counter(degrees)}


def compare(a, b, entries):
    observed = {}
    for item in entries:
        key, value = item.split('=')
        assert key not in observed
        observed[key] = int(value)
    expected = polynomial(a[1:]+b, int(a[0]))
    assert observed == expected
    return len(observed), sum(observed.values())
