"""Reproduction at tolerance 1/8, including legal orbit reconstructions."""
from fractions import Fraction as Q
from itertools import product
r,d=5,2
assert Q(22,7*(2**r-1))<=Q(1,8)<Q(22,7*(2**(r-1)-1))
assert Q(3,2**(d+3))<Q(1,8)<=Q(3,2**(d+2))
A=[2**i for i in range(r+1)]
C=[2**i for i in range(d)]
for i in range(r+1,1001):
    A.append(2*A[-1]-A[i-r-1])
for i in range(d,1002):
    C.append(sum(C[-d:]))
print("1001 reports, lower and upper bits", (C[1001]-1).bit_length(), (A[1000]*2**(r-1)-1).bit_length())
def branch(bit,u):
    return u/2 if bit=='0' else 1-u/2
for n in range(13):
    a=c=0
    for w in map(''.join,product('01',repeat=n)):
        a += '110000' not in w
        c += '00' not in w
        x=Q(13,37)
        y=Q(2*int(16*x)+1,32)
        out=''
        for bit in w[::-1]:
            b='0' if out.startswith('10000') else bit
            x,y = branch(bit,x),branch(b,y)
            assert abs(x-y)<=Q(1,31)
            out=b+out
        assert '110000' not in out
    assert a==A[n] and c==C[n]
def f(x):
    return 2*x*x-1
assert 33**5<2**32
assert f(f(Q(1,8)))>=Q(7,8) and f(Q(7,8))==Q(17,32)
assert all(abs(f(f(x)))<=Q(1,2) for x in (Q(7,8),Q(15,16)))
print("PASS phase, word and orbit bounds")
