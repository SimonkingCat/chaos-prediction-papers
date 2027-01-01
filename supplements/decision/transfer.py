"""First arrivals in the labelled synchronous product, keeping length AND cost."""
from snapshot import F, ACT, PRICES, START, V, GOAL, common, minimal
from collections import Counter
from itertools import combinations

def counts(S, length=10, cap=36):
    # Count words exactly: distinct actions remain distinct, even at a redundant step.
    bucket=Counter({(tuple(S),0):1})
    out=Counter()
    for n in range(length+1):
        nxt=Counter()
        for (states,b),m in bucket.items():
            if all(x==GOAL for x in states):
                out[n,b]+=m
                continue
            for mask,c in zip(ACT,PRICES):
                z=tuple(F[x]|mask for x in states)
                if b+c+max(V[x] for x in z)<=cap:
                    nxt[z,b+c]+=m
        bucket=nxt
    return out

def direct(S,n,fee):
    """Independent brute force for short words."""
    if all(x==GOAL for x in S):return int(n==0 and fee==0)
    if n==0:return 0
    return sum(direct([F[x]|a for x in S],n-1,fee-c)
               for a,c in zip(ACT,PRICES) if c<=fee)

if __name__=='__main__':
    X=(511^24,511^40,511^64)
    for k in range(1,4):
        for s in combinations(X,k):
            c,w=common(minimal(s))
            d=counts(s,9,c)
            assert min(b for n,b in d)==c and d[len(w),c]>0
            for n in range(5):assert direct(s,n,c)==d[n,c]
            print('inactive masks',[511^x for x in s],'minimum fee',c,
                  'first-hit counts by length',sorted((n,d[n,b])for n,b in d))
    print('PASS integer transfer and direct expansion at lengths 0 through 4')
