"""Sensitivity test for AX + Q(z), and exhaustive small adaptive-depth checks."""
from functools import cache


def span(rows):
    out=[0]
    for x in rows:
        out+=[x^v for v in out]
    return out


def matrix(rows,Q,z):
    d=[Q[z]^Q[z^(1<<i)] for i in range((len(Q)-1).bit_length())]
    return list(rows), [sum(((v>>i)&1)<<j for j,v in enumerate(d))
                        for i in range(len(rows))]


def supports(rows,Q,z=0):
    """A single-row test suffices. Input rows full-rank, Q tabulated by mask."""
    a,j=matrix(rows,Q,z)
    for x,y in zip(span(a),span(j)):
        if y.bit_count()>x.bit_count()+1:
            return x,y
    return None


def direct(rows,Q,z,n):
    """All masks on the zero message graph. Compute exact depths by minimax."""
    a,j=matrix(rows,Q,z)
    b=len(a)
    N=n+(len(Q)-1).bit_length()
    def proc(x):
        return sum(((r&x).bit_count()&1)<<i for i,r in enumerate(a))
    group=[(t<<n)|x for x in range(1<<n) for t,v in enumerate(Q) if proc(x)==v]
    assert len(group)==1<<(N-b)
    forms=span([x|(y<<n) for x,y in zip(a,j)])
    full=(1<<len(group))-1
    def column(m):
        return sum(((x&m).bit_count()&1)<<i for i,x in enumerate(group))
    raw=[column(1<<i) for i in range(N)]
    @cache
    def depth(mask,answer):
        answer &= mask
        if answer in (0,mask):
            return 0
        return 1+min(max(depth(mask&c,answer&c),depth(mask&~c,answer&~c))
                     for c in raw if mask&c not in (0,mask))
    for s in range(1<<N):
        old=depth(full,column(s))
        new=min((s^c).bit_count() for c in forms)
        yield s,old,new


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    count=above=0
    for rows in ([1,2],[3,6],[1,6]):
        n=max(rows).bit_length()
        for q in range(256):
            Q=[(q>>(2*i))&3 for i in range(4)]
            for z in range(4):
                assert supports(rows,Q,z) is None
                delta=min(v.bit_count() for v in span(rows)[1:])
                for s,old,new in direct(rows,Q,z,n):
                    assert new<=old
                    count+=1
                    above+=old>delta
    print("PASS mixed raw-coordinate targets",count,"including",above,"above delta")
    rows=[3,12,48]
    Q=[sum(int((z&r)==r)<<i for i,r in enumerate(rows)) for z in range(64)]
    assert all(supports(rows,Q,z) is None for z in range(64))
    assert supports([1],[x.bit_count()%2 for x in range(8)])==(1,7)
    print("PASS disjoint products and a nonnecessary test")


if __name__=="__main__":
    main()
