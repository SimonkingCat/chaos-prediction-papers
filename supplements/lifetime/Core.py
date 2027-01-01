"""Two stored parities, nine independent input bits and at most three probes."""
from functools import cache


@cache
def _balls():
    # Bit i of a row means that i is within distance 3 of the row center.
    return [sum(1 << i for i in range(512) if (i ^ j).bit_count() <= 3)
            for j in range(512)]


def code(masks):
    """Exhaustive decision for linear codes. Return correction masks, bit 0 first."""
    if (not isinstance(masks,(list,tuple)) or
            any(type(m) is not int or not 0<=m<512 for m in masks)):
        raise ValueError("expected a list of nine-bit request masks")
    needed=sum(1 << s for s in set(masks))
    pairs={s if s.bit_count()==4 else 511^s for s in masks if s.bit_count() in (4,5)}
    balls=_balls()
    for i in range(1,512):
        for j in range(i+1,512):
            if (i^j)<j:
                continue
            ctr=(0,i,j,i^j)
            if needed & ~(balls[0]|balls[i]|balls[j]|balls[i^j]):
                continue
            rows=[]
            for s in masks:
                t=min(range(4),key=lambda t:(s^ctr[t]).bit_count())
                rows.append(dict(request=s,stored_xor=t,read_mask=s^ctr[t]))
            return dict(pairs=len(pairs),basis=[i,j],rows=rows)
    return dict(pairs=len(pairs),basis=None,rows=None)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    a=[x for x in range(512) if x.bit_count()==4][::14]
    masks=a+[511^x for x in a]+[x for x in range(512) if x.bit_count() not in (4,5)]
    out=code(masks)
    i,j=out["basis"]
    assert len(out["rows"])==len(masks) and out["pairs"]==9
    for s,r in zip(masks,out["rows"]):
        assert r["request"]==s and r["read_mask"].bit_count()<=3
        assert (0,i,j,i^j)[r["stored_xor"]]^r["read_mask"]==s
    assert code(list(range(512)))["basis"] is None
    print("PASS nine-pair example",len(masks),"masks, basis",i,j,
          "and full request family has no linear radius-three code")


if __name__=="__main__":
    main()
