"""Exact arithmetic for the recurrence and envelope certificates."""
from fractions import Fraction as Q
from math import comb
assert __debug__

def V(d):
    assert 0 <= d <= 1
    a,b,seen=Q(0),Q(1),{}
    while d not in seen:
        seen[d]=a,b
        if d<Q(1,4):
            c,r,t=(d-3*d*d)/2,Q(1,8),4*d
        elif d<=Q(1,2):
            return a+b*(-d*d/2+d-Q(9,112))
        elif d<Q(3,4):
            c,r,t=-d*d+2*d-Q(57,112),Q(1,16),3-4*d
        else:
            c,r,t=3*d/2-Q(39,56),Q(1,16),4*d-3
        a,b,d=a+b*c,b*r,t
    x,y=seen[d]
    return x+y*(a-x)/(y-b)

def risk(s):
    assert s>0
    d=6*s
    if d>1:
        return Q(1,2)-(Q(3,14)-max(0,Q(1,2)-s)**2)/(2*s)
    return (d+d*d-V(d))/(6*d)

def bernstein(poly,l,h):
    coef=[sum(poly[j]*comb(j,i)*l**(j-i)*h**i for j in range(i,5)) for i in range(5)]
    return [sum(coef[j]*comb(i,j)/comb(4,j) for j in range(i+1)) for i in range(5)]

mx=[]
for i,(a,b,c) in enumerate([(2,0,Q(9,112)),(Q(5,2),-1,Q(57,112)),(Q(3,2),Q(-1,2),Q(39,56))],1):
    for d in (Q(i,4),Q(i+1,4)):
        mx.append((a*d*d+b*d+c)**2/(6*d**3))
assert max(mx)==Q(841,1568)
assert (risk(Q(1,8))+Q(1,16))**2*8==max(mx)
for i,(a,b,c,m) in enumerate([(Q(5,2),Q(-3,4),Q(9,28),Q(757,78400)),
        (Q(3,2),Q(-3,4),Q(99,112),Q(42249,313600))],2):
    co=[c*c,2*b*c,2*a*c+b*b,2*a*b-6*Q(13,20)**2,a*a]
    assert min(bernstein(co,Q(i,4),Q(1,4)))==m>0
    print("Bernstein lower bound",m)
assert Q(16*6*7**3,21**4) < Q(13,20)**4
for q,r in [(8,Q(11,56)),(6,Q(4,21)),(30,Q(1514,13335)),(126,Q(1306,21483))]:
    s=Q(1,q)
    assert risk(s)==r
    assert risk(s/4)==s/8+r/2
    print("PASS sigma",s,"risk",r)
for i in range(257):
    d=Q(i,256)
    assert 0<=V(d)<=d
print("PASS endpoints, cycle closure examples and scaled risks")
