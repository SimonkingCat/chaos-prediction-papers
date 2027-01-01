"""Exact finite examples of the modulus and component rule."""
from fractions import Fraction as F
assert __debug__

def integrate(j,t,p):
    # Split at every half-period. Integrate (1-v) * |2^j v-n|^p on [0,t].
    m=2**j
    total=F()
    for i in range(int(2*m*t)+1):
        l,r=F(i,2*m),min(t,F(i+1,2*m))
        n=(i+1)//2
        def prim(v):
            u=m*v-n
            return ((1-F(n,m))*u**(p+1)/(p+1)-u**(p+2)/(m*(p+2)))/m
        total+=(-1 if i%2 else 1)**p*(prim(r)-prim(l))
    return total/t

for p in [1,2,3]:
    for j in range(9):
        for h in range(1,11):
            t=F(1,2**h)
            u=2**j*t
            a=integrate(j,t,p)
            if u<=F(1,2):
                assert a==u**p*(F(1,p+1)-t/(p+2))
            else:
                assert u.denominator==1
                assert a==(1-t/2)*F(1,2**p*(p+1))
print("PASS 270 exact weighted translation integrals")

def rule(root,candidates):
    if not candidates or max(candidates)[0]<root: return root,0
    d,k=max(candidates)
    return d,k+(d==root)
for m in range(1,11):
    result=None
    for i in reversed(range(m)):
        options=[(F(0),0)]+([result] if result else [])
        result=rule(F(1,2),options)
    assert result==(F(1,2),m-1)
print("PASS equal-root chains 1..10")
