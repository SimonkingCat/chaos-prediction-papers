"""R85 necessary degree profiles by certified angular discharging."""
import json
from functools import lru_cache
from pathlib import Path
from faces85 import F, TOP, table, check_radii

if not __debug__:
    raise RuntimeError("Run without -O")


def cat(u,d,k):
    if u==0:
        if d<=4:
            return 0
        if d==5:
            return 1+int(k>=3)
        return 3
    if d<=5:
        return 4
    if d==6:
        return 5+int(k>=4)
    return 7 if d==7 else 8


def load():
    data = json.loads(Path(__file__).with_name('fees85.json').read_text())
    for lam, cuts in data:
        if not cuts:
            continue
        assert len(lam)==9 and all(type(x) is int and 0<=x<=130000 for x in lam)
        hi = table([(int(i>=4),v) for i,v in enumerate(lam)])
        for fees in cuts:
            assert len(fees)==27 and all(type(x) is int for x in fees)
            for f,v in hi.items():
                b=sum(i>=4 for i in f)
                total=sum(fees[3*i+b-int(i>=4)] for i in f)
                assert v<=10000*(total+20)
            yield lam,fees


def vertex(cap,u,d):
    lam,fees=cap
    costs=[]
    for k in range(d+1):
        i=cat(u,d,k)
        a,b,c=fees[3*i:3*i+3]
        for z in {int(0<k<d),min(k,d-k)}:
            credit=(d-k-z)*a+2*z*b+(k-z)*c
            costs.append(-(-2*TOP*lam[i]//10**6)+credit*10000)
    return max(costs)


def profiles(m,cuts):
    n=32-m
    D=6*n-12
    goal=4*(TOP-1)-(2*n-4)*200000
    M=len(cuts)
    C={(u,d):tuple(vertex(v,u,d) for v in cuts) for u in (0,1) for d in range(3,n)}
    add=lambda x,y:tuple(a+b for a,b in zip(x,y))

    @lru_cache(None)
    def best(u,lo,k,t):
        if t<k*lo or t>k*(n-1):
            return None
        if not k:
            return (0,)*M
        out=None
        for d in range(max(lo,t-(k-1)*(n-1)),t//k+1):
            rem=best(u,d,k-1,t-d)
            if rem is None:
                continue
            seq=add(C[u,d],rem)
            out=seq if out is None else tuple(map(max,out,seq))
        return out

    def rows(u,lo,k,t,budget,pre):
        if not k:
            yield pre,budget
            return
        for d in range(max(lo,t-(k-1)*(n-1)),t//k+1):
            rem=best(u,d,k-1,t-d)
            if rem is None:
                continue
            q=tuple(a-b for a,b in zip(budget,C[u,d]))
            if all(a>=b for a,b in zip(rem,q)):
                yield from rows(u,d,k-1,t-d,q,pre+(d,))

    out=[]
    for t in range(3*m,D-3*(n-m)+1):
        x,y=best(0,3,n-m,D-t),best(1,3,m,t)
        if x is None or y is None or min(add(x,y))<goal:
            continue
        for b,q in rows(1,3,m,t,tuple(goal-a for a in x),()):
            budget=add(q,x)
            for s,r in rows(0,3,n-m,D-t,budget,()):
                assert max(r)<=0
                out.append((s,b))
    return sorted(out)


def main():
    check_radii()
    cuts=list(load())
    print("certificates",len(cuts),flush=True)
    data={}
    for m in range(3,11):
        data[m]=profiles(m,cuts)
        print(m,len(data[m]),flush=True)
    expected = json.loads(Path(__file__).with_name('profiles85.json').read_text())
    assert json.loads(json.dumps(data)) == expected


if __name__=='__main__':
    main()
