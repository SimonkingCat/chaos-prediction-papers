"""Finite identities and symbolic branch checks. No floating trigonometry."""
from fractions import Fraction as Q
from itertools import product, combinations

def heat(u):
    return [(u[j-1]+2*u[j]+u[(j+1)%len(u)])/4 for j in range(len(u))]
def quartic(z):
    return 8*z**4-8*z**2+1

def dynamics():
    for row in product([Q(-1),Q(1,3),Q(1)],repeat=6):
        u,z=row[:3],row[3:]
        eta=Q(1,3)
        x=[a+eta*b for a,b in zip(u,z)]
        y=[a+eta*(quartic(c)-b) for a,b,c in zip(heat(x),heat(z),z)]
        assert y==[a+eta*quartic(c) for a,c in zip(heat(u),z)]
        assert sum(heat(u))==sum(u)
    print("729 coordinate checks passed.")

def inverse(bits):
    s=Q(0)
    ans=[]
    for b in reversed(bits):
        s=1-s/4 if b else s/4
        ans.append(s)
    return ans[::-1]

def branches():
    # A sign with k-1 following positive branches has phase distance <=4^-k.
    for k in range(1,9):
        for r,s in combinations(range(k),2):
            for tail in product([0,1],repeat=3):
                at=lambda pos: inverse([int(i==pos) for i in range(2*k)]+list(tail))
                high,low=at(r),at(s)
                assert high[s]<=Q(1,4**k) and 1-low[s]<=Q(1,4**k)
                assert k-1-r>k-1-s
        two_choices={bits for bits in product([0,1],repeat=k+1) if sum(bits)<=1}
        assert len(two_choices)==k+2
    print("Endpoint order and one-mark block counts passed.")

if __name__=="__main__":
    dynamics()
    branches()
