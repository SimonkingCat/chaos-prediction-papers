"""Truth table checks. Use only local standard Python with assertions."""
from itertools import combinations, product
from fractions import Fraction as Q

def triangles():
    pairs=list(combinations(range(4),2))
    for w in product([0,1,2],repeat=6):
        D=[[0]*4 for _ in range(4)]
        for (a,b),weight in zip(pairs,w):
            D[a][b]=D[b][a]=weight
        for diag in [0,1,2]:
            D[0][0]=diag
            brute=min(max(D[i][j] for i in range(4) for j in range(4)
                          if f[i]==f[j]) for f in product([0,1],repeat=4))
            bound=max(min(D[i][j],D[j][k],D[k][i])
                      for i,j,k in product(range(4),repeat=3))
            assert brute==bound
    print("2187 weighted four-pattern tests passed.")

def majority():
    raw=tuple(sum(((x>>i)&1)<<x for x in range(8)) for i in range(3))
    def extend(pool):
        for u,v in combinations(pool,2):
            atoms=[255^(u|v),u&(255^v),v&(255^u),u&v]
            for t in range(16):
                yield pool+(sum(a for i,a in enumerate(atoms) if t>>i&1),)
    M=sum((x.bit_count()>=2)<<x for x in range(8))
    for pool in extend(raw):
        for full in extend(pool):
            for u,v in combinations(full,2):
                atoms=[255^(u|v),u&(255^v),v&(255^u),u&v]
                assert any(0<(M&a)<a for a in atoms)
    a,b,c=raw
    assert M==((a&b)|((a^b)&c))
    print("Two gates with two output wires fail. Four gates suffice for one bit.")

def scalar(t):
    active=[(1<<i)+(1<<((i+1)%t)) for i in range(t)]
    for x in range(1<<t):
        for a,b,c in product(range(2),repeat=3):
            f=Q(1,2)
            if x==0:
                f=int(a+b+c>=2)
            elif (a,b,c)==(0,1,0):
                if x.bit_count()==1:
                    f=1
                elif x in active:
                    f=0
            result=(a^(x.bit_count()%2))+b+c>=2
            assert abs(Q(9 if result else 3,16)-Q(3,4)*f)<=Q(3,16)
if __name__=="__main__":
    triangles()
    majority()
    for t in range(5,11):
        scalar(t)
    print("Scalar encoder checked for 8 through 13 total inputs.")
