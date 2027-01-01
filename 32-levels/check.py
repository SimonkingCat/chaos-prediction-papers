"""Finite checks for the multiscale construction. Python standard library."""
from fractions import Fraction as F
from itertools import product

def scan(word, d, m):
    marks = []
    i = len(word) - d - 2
    while i >= 0 and len(marks) < m:
        if word[i+1:i+d+2] == (1,) * d + (0,):
            marks.append(i)
            i -= d + 1
        i -= 1
    return tuple(marks)

count = 0
for d, m in product(range(1, 5), range(1, 4)):
    for w in product((0, 1), repeat=12):
        ix = scan(w, d, m)
        z = sum(w[i+1:i+d+2] == (1,) * d + (0,) for i in range(12-d-1))
        assert z < 2*m or len(ix) == m
        for t in ix:
            assert scan(w[:t]+(1-w[t],)+w[t+1:], d, m) == ix
        count += 1
print("Scan and free sign checks", count)
for p in range(1, 257):
    pieces, left = [], p
    while left:
        b = min(left, 2+len(pieces))
        pieces.insert(0, b)
        left -= b
    B = length = inv = geom = mesh = 0
    for i, b in enumerate(pieces):
        r = len(pieces) - 1 - i
        B += b
        assert p - B == r*(r+3)//2
        d, m = (B+r+1)//2, 2**(b+1)
        length += 64*m*2**d + d+1
        inv += F(1,m)
        geom += F(2**B,4**d)
        mesh += F(2**B,2**p)
    assert inv <= F(1,2) and geom <= 2 and mesh <= 2
    assert length**2 <= 8192**2*2**p
print("Block allocations and capacity sums for p=1..256 passed")
for t in range(1,257):
    d = max(1, (t-1).bit_length())
    a = [1]
    for n in range(1,t+1):
        a.append(2*a[-1]+a[max(0,n-d-1)])
    assert a[-1] < 4*2**t and 4*4**d <= 16*t*t
print("Upper code counts for T=1..256 passed")
