"""Global rational antiderivative versus the two local decisions."""
from fractions import Fraction as Q
from functools import lru_cache
area = Q(3,14)
@lru_cache(None)
def J(x):
    assert 0<=x<=1
    if x <= Q(1,4):
        return x*x/2
    if x >= Q(3,4):
        return area-(1-x)**2/2
    j = int(4*x)
    s = 4*x-j
    return Q(1,32)+(j-1)*(1+area)/16+(s+J(s))/16

def signed(b,c,s):
    return (J(c+s)-J(c-s)-J(b+s)+J(b-s))/(2*s)

n = positive = 0
for k in range(65):
    for m in range(1,65):
        t,s = Q(k,64),Q(m,1024)
        a,b,c = [(j+t)/16 for j in (6,7,8)]
        x,y,z = signed(a,b,s),signed(b,c,s),signed(a,c,s)
        assert x+y==z and z<=0 and x<0
        assert (y>0)-(y<0)==(k>32)-(k<32)
        coarse=(c-a-abs(z))/2
        fine=(c-a-abs(x)-abs(y))/2
        assert coarse-fine == max(0,y)
        if k==32 and m==64:
            assert coarse==fine==Q(85,1792)
        if k==m==64:
            assert coarse==Q(1,16) and fine==Q(9,224)
        positive += coarse>fine
        n+=1
print("PASS",n,"parameter pairs",positive,"positive gains")
assert positive==2048 and n==4160
for k in range(15):
    half_digits = (k+1)//2
    counts = [[0,0] for _ in range(2**k)]
    for i in range(4**half_digits):
        bucket = counts[i >> (2*half_digits-k)]
        for j in reversed(range(half_digits)):
            digit=(i>>(2*j))%4
            if digit in (0,3):
                bucket[int(digit==3)] += 2
                break
        else:
            bucket[0]+=1
            bucket[1]+=1
    assert Q(sum(map(min,counts)),2*4**half_digits)==Q(1,2**(1+half_digits))
print("PASS aligned binary partitions through 14 bits")
