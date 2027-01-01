"""Signed walks and directed fixed-point intervals. Python 3.10+."""
from collections import deque
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def first(edges):
    roots = {(i, i, 1) for i in range(len(edges))}
    queue = deque((p, 0) for p in roots)
    while queue:
        (i, j, parity), t = queue.popleft()
        if i == j and parity == -1:
            return t
        for a, s in edges[i]:
            for b, r in edges[j]:
                y = (a, b, parity*s*r)
                if y not in roots:
                    roots.add(y)
                    queue.append((y, t+1))
    return None


def graph_checks():
    for n in range(3, 65):
        E = [[((i+1) % n, -1 if i == n-1 else 1)] for i in range(n)]
        E[0].append((2, 1))
        assert first(E) == (n-1)**2+1
    # Compare against exact linear images of [-1,1]^3 for all signed matrices.
    for coeff in product((-1, 0, 1), repeat=9):
        A = [coeff[3*i:3*i+3] for i in range(3)]
        t = first([[(j, w) for j, w in enumerate(row) if w] for row in A])
        assert t is None or t <= 7
        # E is oriented as the transpose dynamics. Transpose the matrix too.
        M = list(zip(*A))
        powers = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        box = [1]*3
        found = None
        for step in range(1, 8):
            powers = [[sum(x*y for x, y in zip(row, col)) for col in zip(*powers)]
                      for row in M]
            box = [sum(abs(x)*y for x, y in zip(row, box)) for row in M]
            if box != [sum(map(abs, row)) for row in powers]:
                found = step
                break
        assert found == t
    print("Signed matrices", 3**9, "cycle lengths 3 through 64")


S = 10**36
assert S*2*4**69 < factorial(69)


def down(u):
    """Floor enclosure of S*tanh(u/(10*S)) via exp(abs(u)/(5*S))."""
    a = abs(u)
    assert a <= 20*S
    e = S
    for i in range(68, 0, -1):
        e = S + a*e//(5*S*i)
    if u < 0:
        e += 64
        return S*(S-e)//(S+e)
    return S*(e-S)//(S+e)


def step(z, h, upper=False):
    x, y = z
    mul = -1 if upper else 1
    return tuple(mul*down(mul*(v+10*h)) for v in (12*x+5*y, 3*x+10*y))


def above(a, b):
    return all(x >= y for x, y in zip(a, b))


def two_sites():
    H = 6*S//1000
    B = (88*S//100, 75*S//100)
    C = (9018*S//10000, 7871*S//10000)
    assert above(step(B, -H), B) and above(C, step(C, H, True))
    assert sum(step(step(B, -H), -H)) > sum(C)-4*S//100
    r, D = 121*S//10000, 4*S//100
    for j in range(800):
        d = -D+j*S//10000
        z = (r+d, r-d-S//10000)
        for _ in range(40):
            z = step(z, -H)
        assert above(z, B)
    U = 16*S//1000, 24*S//1000
    for _ in range(34):
        U = step(U, 0)
    assert above(U, B)
    for n in (499956840956148, 499956840956150):
        h = n*S//10**17
        a = b = (6*S//1000, 14*S//1000)
        for t in range(1, 151):
            a, b = step(a, -h), step(b, -h, True)
            if sum(a) > 2*r or sum(b) < 0:
                break
            assert 0 <= sum(a) <= sum(b) <= 2*r
        assert (sum(a) > 2*r if n % 10 == 8 else sum(b) < 0 and t == 84)
        print("h in units of 1e-17", n, "central exit", t)
    inputs = [15*S//10**10 + i*S//1000 for i in (6, -3, -3)]
    assert sum(-down(-10*v) for v in inputs) < -3*164*S//10**10
    print("800 ordered strips, two invariant corners and three-site example passed")


graph_checks()
two_sites()
