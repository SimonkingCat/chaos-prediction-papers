"""Integer checks of the bit-count table. Python 3.8+, no dependencies."""
from math import comb

def det(rows):
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**i * a * det([v[:i]+v[i+1:] for v in rows[1:]])
               for i,a in enumerate(rows[0]) if a)

def step(v,B):
    return tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*B))

A=((2,1,2),(1,1,3),(0,0,5))
B=((2,1),(1,1))
L=((1,0,-1),(0,1,-1))
assert tuple(step(v,A) for v in L)==tuple(step(v,L) for v in B)
assert det([(1,0),step((1,0),B)])==1
assert max(sum(map(abs,row))+1 for row in A)==6
assert 6**2 < 2*128**2
assert 2*90**2<128**2
assert 22*128<=7*403 and 256<360<403<=512

def check(H,M,D,select,b):
    rows=list(D)
    for _ in range(H):
        rows.extend([step(v,M) for v in rows[-len(D):]])
    r=len(M)
    W=[rows[i] for i in select]
    delta=abs(det(W))
    assert delta>0
    gamma_num=max(sum(abs(det(W[:i]+[v]+W[i+1:])) for i in range(r))
                  for v in rows)
    assert 22*128*gamma_num<=7*403*delta
    lo,hi=delta*360**r,delta*403**r
    assert 2**(b-1)<lo<=hi<=2**b
    print('H =',H,'dimension =',r,'exact bits at p=7 =',b)

for H,rel,fast,full in [(100,155,241,397),(1000,1405,2331,3736)]:
    check(H,B,[(1,0)],(0,-1),rel)
    check(H,[(5,)],[(1,)],(-1,),fast)
    check(H,A,[(1,0,0),(0,1,0),(0,0,1)],(-1,1,-3),full)
for size in range(2,6):
    for q in [1,2,10,43]:
        assert det([[comb(i*q,k) for k in range(size)] for i in range(size)])==q**comb(size,2)
print('Factor, separation, doubling constants and unit Jordan minor checks passed')
