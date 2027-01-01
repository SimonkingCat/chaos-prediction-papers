"""Rebuild the finite bounds using exact integers and rational divisions."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb

D=7290**9
p=[729+8*i*i*(27-2*i) for i in range(10)]
W=[[comb(9,j)*n**j*(7290-n)**(9-j) for j in range(10)] for n in p]
assert all(sum(r)==D and min(r)>0 for r in W)
assert W==[r[::-1] for r in W[::-1]]
B=[r[5:] for r in W[5:]]
A=[[r[j]-r[9-j] for j in range(5,10)] for r in W[5:]]

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))
def cone(v):
    return min(v)>=0 and all(x<=y for x,y in zip(v,v[1:]))
def trajectories(M,t):
    assert all(cone([sum(r[k:]) for r in M]) for k in range(5))
    U=[[1]*5]
    for _ in range(6):
        U.append([dot(r,U[-1]) for r in M])
    assert cone([D*x-y for x,y in zip(U[t],U[t+1])])
    return U
G=trajectories(A,4)
S=trajectories(B,5)

@lru_cache(None)
def post(w,i):
    if not w:
        return tuple(int(x==i) for x in range(10))
    v=post(w[:-1],i)
    return tuple(sum(v[k]*W[k][j] for k in range(10))
                 if (j>=5)==(w[-1]=="1") else 0 for j in range(10))

def positive(w,i):
    v=post(w,i)
    return v[5:] if w[-1]=="1" else v[:5][::-1]
def precedes(v,u):
    return all(sum(v[k:])*sum(u)<=sum(u[k:])*sum(v) for k in range(1,5))
def expect(v,U,t):
    return Q(dot(v,U[t]),sum(v)*D**t)
@lru_cache(None)
def target(w,i,t):
    v=positive(w,i)
    if t==1: # q1
        return (1+(1 if w[-1]=="1" else -1)*expect(v,G,1))/2
    return 1-expect(v,S,t) # F2 or F3

def word(x,d):
    return format(x,"0%db"%d)
def group(w,r,k):
    assert w[-1]=="1"
    m=min(r,len(w)-len(w.rstrip("1")))
    if k==5:
        return m-1
    return int(w[-3]) if m==1 else m
def upper(d,r,k,h,limit):
    rows=[[] for _ in range(k)]
    for x in range(1,2**d,2):
        w=word(x,d)
        rows[group(w,r,k)].append(w)
    maximum=0
    for words in rows:
        low=positive(min(words),0)
        high=positive(max(words),9)
        for w in words:
            for i in range(10):
                v=positive(w,i)
                assert precedes(low,v) and precedes(v,high)
        for t in range(1,h+1):
            for mat,factor in ((G,4),(S,2)):
                error=(expect(high,mat,t)-expect(low,mat,t))/factor
                assert 0<=error<=Q(limit,10**6)
                maximum=max(error,maximum)
    print("Upper",d,r,k,h,"worst radius rounded up in millionths",
          -(-maximum.numerator*10**6//maximum.denominator))

def interval(w,t):
    vals=[target(w,i,t) for i in range(10)]
    return min(vals),max(vals)
def separated(a,b):
    return max(a[0]-b[1],b[0]-a[1])>Q(1,50)
def scalar_clique(d,k):
    # For suffixes of length eight require disjoint ranges for all priors.
    items=[]
    for x in range(2**d):
        w=word(x,d)
        if d==8:
            items.append((*interval(w,1),x))
        else:
            for i in range(10):
                q=target(w,i,1)
                items.append((q,q,x))
    chosen=[]
    for a,b,x in sorted(items,key=lambda z:z[1]):
        if not chosen or a-chosen[-1][1]>Q(1,50):
            chosen.append((a,b,x))
    assert len(chosen)==k and len(set(x for a,b,x in chosen))==k
    print("q1 clique",d,[x for a,b,x in chosen])
def joint_clique(d,t,reps):
    reps=[word(x,d) for x in reps]+[word(2**d-1-x,d) for x in reps]
    for w,v in combinations(reps,2):
        coord=t if w[-1]==v[-1] else 1
        a,b=interval(w,coord),interval(v,coord)
        if d==8:
            assert separated(a,b)
        else:
            assert max(a[1]-b[0],b[1]-a[0])>Q(1,50)
    print("Joint clique",d,t,len(reps))

if __name__=="__main__":
    for args in [(5,5,6,1,8652),(6,5,5,1,9889),(6,5,6,2,9956),
                 (6,6,7,5,7019),(8,5,6,5,9897)]:
        upper(*args)
    for d in range(5,9):
        scalar_clique(d,12 if d==5 else 10)
        full="1"*d
        for i in range(5):
            flip=word((1<<d)-1-(1<<i),d)
            if d==8:
                assert separated(interval(full,1),interval(flip,1))
            else:
                assert target(full,9,1)-target(flip,9,1)>Q(1,50)
    assert target("11111",0,2)-target("11111",9,2)>Q(1,50)
    for d in [6,7]:
        joint_clique(d,2,[1,5,3,7,15,63])
        joint_clique(d,3,[1,5,3,7,15,31,2**d-1])
        assert target(word(31,d),0,3)-target("1"*d,9,3)>Q(1,50)
    joint_clique(8,2,[1,29,3,7,15,63])
    print("PASS")
