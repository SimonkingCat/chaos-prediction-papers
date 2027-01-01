"""Rational brackets and exhaustive word counts for p=2."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
def bracket(terms):
    return tuple(sorted([sum(terms),sum(terms[:-1])]))
def arctan(x):
    return bracket([(-1)**i*x**(2*i+1)/(2*i+1) for i in range(24)])
def trig(x, k):
    return bracket([(-1)**i*x**(2*i+k)/factorial(2*i+k) for i in range(11)])
def log(x):
    t = (x-1)/(x+1)
    v = 2*sum(t**(2*i+1)/(2*i+1) for i in range(26))
    return v, v+2*t**53/(53*(1-t*t))
a,b = arctan(Q(1,5))
c,d = arctan(Q(1,239))
lo,hi = 16*a-4*d,16*b-4*c
def show(tag, i, left):
    l = Q(left)
    assert l < i[0] <= i[1] < l + Q(1,10**11)
    print(tag, "in", left, "+ (0,1e-11)")
show("left", ((1-trig(hi/34,1)[1])/2,(1-trig(lo/34,1)[0])/2),"0.45386582026")
show("right", ((trig(hi/64,0)[0]-trig(hi/64,1)[1])/2,
               (trig(lo/64,0)[1]-trig(lo/64,1)[0])/2),"0.47486389093")
x,y = Q("2.20556943040058"),Q("2.20556943040060")
assert x*x*(x-2)<1<y*y*(y-2)
show("rate", (log(x)[0]/log(Q(2))[1],log(y)[1]/log(Q(2))[0]),"1.14115117657")
f,g=[1,2,4],[1,3,7]
for n in range(10):
    if n>2:
        f.append(2*f[-1]+f[-3])
        g.append(2*g[-1]+g[-3])
    words=list(map(''.join,product('+-m',repeat=n)))
    assert f[n]==sum(all(i>=2 and w[i-2:i]=='++' for i,c in enumerate(w) if c=='m') for w in words)
    assert g[n]==sum(all(set(w[i+1:i+3])<={'+'} for i,c in enumerate(w) if c=='m') for w in words)
print("PASS backward and forward counts, lengths 0..9")
