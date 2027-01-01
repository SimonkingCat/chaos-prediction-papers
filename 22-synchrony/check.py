from fractions import Fraction as Q
from math import exp
assert __debug__
def t(r):
    if r<=0: return 0.
    if r>=1: return 1.
    z=1/r-1/(1-r)
    if z>700:return 0.
    return 1/(1+exp(z))
def step(p,kind):
    x,y=p
    return (t(abs(x*(1-2*y)))*(-1 if kind and y>0.5 else 1),0)
def obs(p):
    x,y=p
    z=x*(1-2*y)
    return (t(abs(z)),t(z-1),t(-z-1))
for i in range(1,100):
    x=Q(i,25);a=x*x+1
    for j in range(1,20):
        u=Q(j,20)
        assert 1/(a*u)+(a-x)/(a*x*u)==1/(x*u)
    r=Q(i,200)
    assert (1-r)/r<1+1/r-1/(1-r)
for i in range(-32,33):
    for j in range(17):
        p=(i/16,j/16)
        a,b=step(p,0),step(p,1)
        assert obs(a)==obs(b) and step(a,0)==step(b,1)
assert step((-1,1),1)==(-1,0)
print('PASS switch algebra and 1105 sample points. Universal lower bound uses continuity.')
