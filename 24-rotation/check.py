"""Exact drift and covering certificates."""
from fractions import Fraction as F
from math import isqrt
assert __debug__
N=10**6
P=1<<128
A=(isqrt(5*P*P)-P)//2
assert (2*A+P)**2<5*P*P<(2*A+2+P)**2
for a,b,c,d,lower,maxdrift in [(2584,4181,1597,2584,25410,F(1,40)),
 (987,1597,1597,2584,66697,F(9,136)),(987,1597,610,987,174896,F(1,8))]:
    assert b*c-a*d==1
    v=(N-b-d+1)*min(F(A,P)-F(a,b),F(c,d)-F(A+1,P))
    assert v>F(lower,10**6)>maxdrift
    print("Excluded all sizes below",b+d)
for B,q,p,upper in [(9,6765,4181,60467),(11,4181,2584,58355),(18,2584,1597,61353)]:
    e=F((q+B-1)//B,2*q)+F((N-1)*(abs(q*A-p*P)+2*q),2*P*q)
    assert e<F(upper,10**6)<F(1,16)
    print("PASS",B,q,"upper error",e)
assert [(n-1).bit_length() for n in (8000000,6765,4181,2584)]==[23,13,13,12]
