"""R89. Compatible Fourier support for graph summaries Y + Q(z).

Only linear controls in z are available in this test. The final paragraph
of Pair.md has a separate theorem on mixed raw-coordinate reads.
"""
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def mix(rows, u):
    s = 0
    for i in indices(u):
        s ^= rows[i]
    return s


def kernels(rows, k):
    """A basis of the row dependencies, tracking every elimination."""
    basis = {}
    for i in range(k):
        x, tag = rows[i], 1 << i
        while x:
            a = x.bit_length() - 1
            if a not in basis:
                basis[a] = x, tag
                break
            row, op = basis[a]
            x, tag = x ^ row, tag ^ op
        else:
            yield tag


def quadratic(k, triples, directions=None):
    """Select compatible frequencies or give a dual contradiction.

    k control bits. triples[i] lists pairs 0 <= a < b < k
    in the algebraic normal form of Q_i, after removing affine terms.
    directions are nonzero binary masks on the output coordinates.
    General number of output coordinates, including 2 and 3.
    """
    if type(k) is not int or k < 0:
        raise ValueError("invalid input width")
    forms = [tuple(q) for q in triples]
    width = len(forms)
    if directions is None:
        directions = range(1, 1 << width)
    polar = []
    for form in forms:
        rows = [0] * k
        for i, j in form:
            if not 0 <= i < j < k:
                raise ValueError("quadratic terms need ordered distinct indices")
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
        polar.append(rows)
    # Each augmented equation stores its witness bitset as well.
    system = {}
    labels = []
    for u in directions:
        if type(u) is not int or not 0 < u < (1 << width):
            raise ValueError("invalid output direction")
        rows = [mix(column, u) for column in zip(*polar)]
        for v in kernels(rows, k):
            x = sum(v << (i*k) for i in indices(u))
            y = sum((v >> a) & (v >> b) & 1 for i in indices(u)
                    for a, b in forms[i]) & 1
            tag = 1 << len(labels)
            labels.append((u, v))
            while x:
                b = x.bit_length() - 1
                if b not in system:
                    system[b] = x, y, tag
                    break
                p, q, r = system[b]
                x, y, tag = x ^ p, y ^ q, tag ^ r
            else:
                if y:
                    certificate = {}
                    for j in indices(tag):
                        direction, z = labels[j]
                        certificate[direction] = certificate.get(direction, 0) ^ z
                    return dict(frequencies=None, obstruction=certificate)
    result = 0
    for b, (row, rhs, _) in sorted(system.items()):
        if parity(row & result) != rhs:
            result |= 1 << b
    frequencies = [(result >> (i*k)) & ((1 << k)-1) for i in range(width)]
    return dict(frequencies=frequencies, obstruction=None)


def support(table, k):
    return {v for v in range(1 << k)
            if sum((-1)**(((table >> z) & 1) ^ parity(v & z))
                   for z in range(1 << k))}


def table(form, k):
    return sum((sum((z >> a) & (z >> b) & 1 for a, b in form) & 1) << z
               for z in range(1 << k))


def verify(k, forms, masks, result):
    # Independent of row elimination, using truth tables on small inputs.
    tables = [table(f, k) for f in forms]
    if result["frequencies"] is not None:
        assert all(mix(result["frequencies"], u) in support(mix(tables, u), k)
                   for u in masks)
    else:
        cert = result["obstruction"]
        assert set(cert) <= set(masks)
        acc = 0
        for u, v in cert.items():
            t = mix(tables, u)
            shift = (t >> v) & 1
            assert all((((t >> z) ^ (t >> (z ^ v))) & 1) == shift
                       for z in range(1 << k))
            acc ^= shift
        assert acc == 1
        for i in range(len(forms)):
            x = 0
            for u, v in cert.items():
                if u >> i & 1:
                    x ^= v
            assert x == 0


def main():
    if not __debug__:
        raise RuntimeError("do not use -O")
    supports = [support(f, 3) for f in range(256)]
    for f, g in product(range(256), repeat=2):
        assert all(any(x ^ y in supports[g] for y in supports[f ^ g])
                   for x in supports[f])
    print("PASS 65536 sign pairs, extension at every supported first frequency")
    edges = list(combinations(range(3), 2))
    catalog = [tuple(edges[i] for i in indices(v)) for v in range(8)]
    failures = 0
    for forms in product(catalog, repeat=3):
        for omitted in range(8):
            masks = [u for u in range(1, 8) if u != omitted]
            result = quadratic(3, forms, masks)
            verify(3, forms, masks, result)
            if result["obstruction"] is not None:
                assert not omitted
                failures += 1
    assert failures == 168
    print("PASS 4096 quadratic systems, 168 obstructions, all require seven directions")
    rng = Random(89)
    for k in range(4, 8):
        for i in range(32):
            forms = [[t for t in combinations(range(k), 2) if rng.randrange(2)]
                     for _ in range(3)]
            masks = [u for u in range(1, 8) if u != i % 8]
            result = quadratic(k, forms, masks)
            verify(k, forms, masks, result)
            if i % 8:
                assert result["frequencies"] is not None
    print("PASS 128 additional systems with 4 to 7 input coordinates")


if __name__ == "__main__":
    main()
