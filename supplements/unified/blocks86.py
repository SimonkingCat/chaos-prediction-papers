"""Exact block-parity prediction and protection. No circuit search in optimum()."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import inf


def optimum(sizes, weights, price, *, error, sensors, gates, bits, labels,
            start=0, read=0, gate=0, bit=0):
    """price(i, t) is the nondecreasing hedge cost at integer date t (may be inf).
    Reports are weight times parity. The optional base cost can be added to
    every candidate at its own date, before comparison, if needed.
    """
    def rat(v):
        if isinstance(v, (float, bool)) or Q(v) < 0:
            raise ValueError("use nonnegative exact inputs")
        return Q(v)
    sizes = tuple(sizes)
    weights = tuple(map(rat, weights))
    if len(sizes) != len(weights) or any(type(n) != int or n < 1 for n in sizes):
        raise ValueError("one positive block size per weight required")
    if any(type(n) != int or n < 0 for n in (sensors,gates,bits,labels)) or labels < 1:
        raise ValueError("integer caps and at least one label required")
    error,start,read,gate,bit = map(rat, (error,start,read,gate,bit))
    mandatory = {i for i,w in enumerate(weights) if w > 2*error}
    opt = sorted(set(range(len(sizes))) - mandatory)
    cap = min(bits, labels.bit_length()-1)
    best = None
    for j in range(len(opt)+1):
        for more in combinations(opt, j):
            known = mandatory.union(more)
            n = sum(sizes[i] for i in known)
            lo, hi = max(len(known), n-gates), min(n, cap)
            if n > sensors or lo > hi:
                continue
            s = lo if bit >= gate else hi
            t = int(start+read*n+bit*s+gate*(n-s))
            fee = sum(price(i,t) for i in opt if i not in known)
            row = (fee, t, n, n-s, s, tuple(sorted(known)))
            if fee < inf and (best is None or row < best):
                best = row
    if best is None:
        return None
    return dict(zip(('fee','date','sensors','gates','bits','known'),best))


def check_small():
    """Directly compare with all circuits on a full cube of three input bits.
    Free choice of up to q input coordinates. No use of the block formula.
    """
    from audit86 import outputs
    full = tuple(range(8))
    inp = [sum(((x >> j) & 1) << x for x in full) for j in range(3)]
    options = set()
    for q in range(4):
        for raw in combinations(inp,q):
            pools = {frozenset(raw)}
            for g in range(3):
                for pool in pools:
                    for b in range(min(3,len(pool))+1):
                        for out in combinations(pool,b):
                            part = {}
                            for x in full:
                                msg = tuple((w >> x)&1 for w in out)
                                part[msg] = part.get(msg,0) | 1 << x
                            options.add((q,g,b,tuple(part.values())))
                if g < 2:
                    pools = {pool | {w} for pool in pools for a,b in combinations(pool,2)
                             for w in outputs(a,b) if w and not w&1 and w not in pool}
    tested = 0
    for sizes in ((3,), (2,1), (1,2), (1,1,1)):
        weights = (4,2,1)[:len(sizes)]
        def price(i,t):
            return (i+1)*(1+t) if t < 3+i else inf
        parities = []
        for i,n in enumerate(sizes):
            mask = ((1 << n)-1) << sum(sizes[:i])
            parities.append(sum(((x & mask).bit_count()%2) << x for x in full))
        unknown = {cell: [i for i,w in enumerate(parities) if 0 < w & cell < cell]
                   for cell in range(1,256)}
        for read, gate, bit in ((0,0,0), ('1/3','1/2',1), (0,1,'1/3')):
            data = []
            for q,g,b,p in options:
                t = int(q*Q(read)+g*Q(gate)+b*Q(bit))
                err = max((weights[i] for cell in p for i in unknown[cell]),default=0)
                fee = max(sum(price(i,t) for i in unknown[cell]) for cell in p)
                data.append((q,g,b,len(p),err,fee))
            for q,g,b,m,e in product(range(4),range(3),range(4), (1,2,3,4,8), (0,1,2,4)):
                actual = min((f for a,c,d,k,r,f in data
                              if a<=q and c<=g and d<=b and k<=m and r<=e),default=inf)
                pred = optimum(sizes,weights,price,error=Q(e,2),sensors=q,gates=g,
                               bits=b,labels=m,read=read,gate=gate,bit=bit)
                assert actual == (pred['fee'] if pred else inf), (sizes,q,g,b,m,e,actual,pred)
                tested += 1
    print("PASS block theorem on", tested, "full-cube cases")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    check_small()
    for limit in (1,2,3,4,5):
        print("gate budget",limit,optimum([3,2,2],[4,2,1],
              lambda i,t: [50,12,7][i]*(t+1),error=1,
              sensors=7,gates=limit,bits=3,labels=8,gate="1/8",bit="1/4"))
