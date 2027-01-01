"""Closed-form calibration of a quote and intervention in the two ordered models."""
from math import inf

if not __debug__:raise RuntimeError('enable assertions')

def weight_price(z):
    # 10 units of base weight and 16 extra unit sites. ell=2, k=4.
    D=26-z
    assert 0<=z<=26
    return inf if z<12 else 8*D+(D%2)
def free(z):
    return 0 if z<12 else z if z==26 else z-2

def check15():
    v=[inf]*26+[0]
    for _ in range(27):
        v=[min([v[z]]+[a*a+v[min(26,free(z)+a)] for a in range(5)])
           if z>=12 else inf for z in range(27)]
    assert v==list(map(weight_price,range(27)))
    for i in range(12):
        assert free(i)+4<12
    for low in range(12,27):
        z=low
        pay=0
        candidates=list(range(low,27))
        while z<26:
            a=2+min(2,26-z)
            pay+=a*a
            candidates=[min(26,free(x)+a) for x in candidates]
            z=candidates[0]
        assert set(candidates)=={26} and pay==v[low]
    for z in (21,22,23):
        t=z
        costs=[]
        while v[t]!=inf:
            costs.append(v[t])
            t=free(t)
        print('15 initial active weight',z,'guarantee',costs,'loss',len(costs))
    assert v[21]==41 and v[19]==57 and v[20]==48 and v[18]==64
    assert (v[21]-v[23])/2==8
    print('15 at budget 50: exact z=22 allows one wait; report 22 +/- 1 allows none.')

def check43():
    # Postprocess the independently regenerated Table 1 in paper 43.
    C=((6,11,20,41),(5,8,14,27,65),(3,5,8,15,27,67),
       (2,3,4,6,10,19,36,126),(1,1,1,1,1,1,1,2,3,4,6,11,21,43))
    assert all(c<=d for curve in C for c,d in zip(curve,curve[1:]))
    for i,curve in enumerate(C):
        print('43 shock',i+1,'last wait at budgets 6 10 18 40 126',
              [sum(c<=b for c in curve)-1 for b in (6,10,18,40,126)],
              'physical loss',len(curve))
    assert all(row[0]<=6 and row[1]<=11 and row[2]<=20 and row[3]<=41 for row in C)
    # Row 1 has the least initial mean, so its policy handles the union
    # for the equal-row model. Sites 6,7 and no shock already recover.
    assert sum(max(row[t] for row in C)<=18 for t in range(4))==2
    print('43 equal rows: waiting one step costs 5 more under the worst single shock.')

if __name__=='__main__':
    check15()
    check43()
