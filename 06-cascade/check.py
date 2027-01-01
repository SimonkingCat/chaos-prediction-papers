"""Transient peak and fixed-mesh certificate in rational arithmetic."""
from fractions import Fraction as F
assert __debug__
eps=F(1,4)
def R(z):
    x,y=z
    return (x/2-x**3/64+eps/128, x/4+3*y/4-y**3/32+eps/32)
s=(eps,eps)
r=R(s)
r2=R(r)
assert r==(F(519,4096),F(527,2048))
assert r2==(F(287086139561,4398046511104),F(63758052561,274877906944))
assert all(x<min(y,eps) for x,y in zip(r2,r))
peak=max(r)
assert peak-eps==F(15,2048)
print("PASS transient peak",peak)
tau=F(1,10**6)
mesh=F(1,2**32)
assert mesh<=tau/4*(eps/128)
def update(x,side):
    return tuple(side*(side*z//mesh)*mesh for z in R(x))
l=u=low=high=s
v=(F(1),F(1))
for step in range(1,5001):
    l,u,v=update(l,1),update(u,-1),update(v,-1)
    low=tuple(map(max,low,l))
    high=tuple(map(max,high,u))
    top=tuple(map(max,high,v))
    if max(b-a for a,b in zip(low,top))<tau:
        break
else:
    raise AssertionError("the sample enclosure failed")
assert max(low)<=peak<=max(top)
print("PASS steps",step,"lower",low,"upper",top)
