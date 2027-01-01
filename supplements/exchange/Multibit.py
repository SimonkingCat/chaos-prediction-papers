"""R87 supplement: exact trade-off for 36 future requests. Standard Python >=3.10.

Bit order is low coordinate first. All sums of vectors use XOR.
Prices count original binary probes. Output relabeling and logic are free.
"""
from itertools import product, combinations
from functools import reduce
from operator import xor

# (r, v, u, diagonal, dual witness)
ROWS = ((1,8,2,0,6), (1,11,3,1,14), (2,11,9,2,9), (2,13,13,0,12),
        (2,14,12,2,13), (4,8,16,0,2), (4,14,20,4,10), (7,8,26,0,3),
        (7,13,31,5,11))
BASIS = (4,3,16,11,29)
ROOT = (1,2,4,7)
PIVOTS = (8,0,1,2,3)  # zero-based row ids in order of prefix length


def add(items):
    return reduce(xor,items,0)


def dot(a,b):
    return (a&b).bit_count()&1


def linear(m, values):
    return add(x for i,x in enumerate(values) if m>>i&1)


def span(vectors):
    values = {0}
    for v in vectors:
        values |= {x^v for x in values}
    return values


def quadratic(z):
    return sum(dot(i,z)*dot(j,z)<<k
               for k,(i,j) in enumerate(((1,2),(1,8),(2,4),(2,8),(4,8))))


def lengths(k):
    if type(k) is not int or k<7:
        raise ValueError("k must be an integer >= 7")
    return [k]+[2*(k+2)*3**j for j in range(4)]


def minimum(k,bits):
    blocks = lengths(k)
    if type(bits) is not int or bits<0:
        raise ValueError("bits must be a nonnegative integer")
    if bits<5:
        m = 5-bits
        d = sum(blocks[:m])+2+(m==1)
        return d,d
    if bits==5:
        return 2,3
    d = 2 if bits<8 else 1 if bits<21 else 0
    return d,d


def report(k=7,bits=5):
    online,affine = minimum(k,bits)
    raw = sum(lengths(k))
    base = raw+2
    out = dict(k=k,bits=bits,block_sizes=lengths(k),states_exponent=raw+22,
               requests=36,no_summary=base,online=online,affine=affine,
               saved=base-online,nonlinear_gain=affine-online,
               marginal=minimum(k,bits-1)[0]-online if bits else None)
    if bits==5:
        out.update(generation=raw+5,affine_generation=raw,one_use_total=raw+7,
                   affine_one_use_total=raw+3,break_even_versus_given_affine=5)
    return out


def answer(k,bits,i,j,copy,p,z,t,*,affine=False):
    """Replay one request on a quotient state.

    p lists five raw block parities as bits of an integer. Reading one
    uncached parity goes through the whole corresponding block. t is
    the 18-bit vector of tags. The code is specified by its action here,
    not by lookup on (p,z,t) during the online phase.
    """
    if any(type(a) is not int or not 0<=a<n for a,n in
           ((i,9),(j,2),(copy,2),(p,32),(z,16),(t,1<<18))):
        raise ValueError("invalid row, state or request")
    minimum(k,bits)
    r,v,u,d,_ = ROWS[i]
    tag = 2*i+copy
    y = sum(dot(a,p)<<l for l,a in enumerate(BASIS))
    g = linear(u,BASIS)
    need_z = d ^ (j*r)
    lag = (t>>tag)&1
    if bits<5:
        m = 5-bits
        stored = p>>m
        unpaid = g & ((1<<m)-1)
        q = sum(n for l,n in enumerate(lengths(k)) if unpaid>>l&1)
        price = 0 if not need_z else 1 if need_z in ROOT else 2
        return dot(g>>m,stored)^dot(unpaid,p)^lag^dot(need_z,z), q+1+price
    if bits==5 and not affine:
        stored = y^quadratic(z)
        first = dot(r,z)
        second = lag^(first*dot(v,z))
        return dot(u,stored)^second^(j*first), 2
    if bits>=21:
        # 18 answers with j=0 and the first three z bits are stored.
        return (dot(u,y)^lag^dot(d,z)) ^ (j*dot(r,z&7)), 0
    known = 0 if bits==5 else 1 if bits<8 else 7
    # Store Y and the indicated low z bits. A spare bit need not be used.
    choice = min((0 if not x else 1 if x in ROOT else 2,x)
                 for x in range(8) if (x^need_z)&~known==0)
    return dot(u,y)^lag^dot(known&z,need_z^choice[1])^dot(choice[1],z), 1+choice[0]


def audit_table():
    assert len(span(BASIS))==32
    assert [linear(ROWS[i][2],BASIS) for i in PIVOTS]==[1,3,7,15,31]
    assert all(len(span(r[2] for k,r in enumerate(ROWS) if k!=i))==32 for i in range(9))
    assert add(dot(d,a) for r,v,u,d,a in ROWS)==1
    assert all(add(a for _,_,u,_,a in ROWS if u>>j&1)==0 for j in range(5))
    assert min(sum(dot(w,u) for _,_,u,_,_ in ROWS) for w in range(1,32))==3
    for r,v,u,d,a in ROWS:
        assert r in ROOT and dot(r,7) and not dot(v,7)
        assert not dot(r,a) and not dot(v,a)
        for z in range(16):
            assert dot(u,quadratic(z))==dot(r,z)*dot(v,z)^dot(d,z)
        planes = [{d^j*r^b*v^e for b in (0,1) for e in (0,*ROOT)} for j in (0,1)]
        assert planes[0]&planes[1]=={d,d^r,d^v,d^r^v}
    assert all(quadratic(z)!=quadratic(15) for z in range(15))
    print("PASS 9 nonlinear identities on 16 z states, dual XOR and plane certificates")


def audit_projections():
    # Enumerate all possible lower-dimensional tag+z projections of
    # a sum of <=2 probes, discarding every raw X coordinate.
    tests = {0,*ROOT}
    for i,(_,v,*_) in enumerate(ROWS):
        for l in (0,1):
            tests.update({(16<<(2*i+l))^(b*v) for b in (0,1)})
    ball = {x^y for x in tests for y in tests}
    for i,(r,v,u,d,a) in enumerate(ROWS):
        options = set.intersection(*[{x^(16<<(2*i+l))^d^j*r for x in ball}
                                      for l,j in product(range(2),repeat=2)])
        assert {x for x in options if x<16}=={d,d^r,d^v,d^r^v}
        assert all(x>>4 in (0,3<<(2*i)) for x in options)
    # Any c independent tag projections touch at most 2c distinct tags.
    mins=[]
    for c in range(8):
        low=99
        for group in combinations(ROWS,9-c):
            ru = len(span(u for _,_,u,_,_ in group)).bit_length()-1
            rz = min(len(span(r^b*v for (r,v,*_),b in zip(group,choices))).bit_length()-1
                     for choices in product(range(2),repeat=len(group)))
            low=min(low,ru+rz+c)
        mins.append(low)
    assert min(mins)>=8
    print("PASS all projected <=2-probe sums, one-probe rank lower bounds",mins)


def audit_moments(k):
    sizes = lengths(k)
    tested=0
    for m in range(1,6):
        D = minimum(k,5-m)[0]
        # One future query for each chosen prefix. The j for the shortest
        # prefix forces an extra root test (two for prefix length one).
        requests = [(i,0 if i==8 else 1 if i in (0,3) else 0) for i in PIVOTS[m-1:]]
        assert len(requests)==6-m
        for count in range(1,len(requests)+1):
            for A in combinations(requests,count):
                mask = add(linear(ROWS[i][2],BASIS) for i,j in A)
                raw = sum(n for h,n in enumerate(sizes) if mask>>h&1)
                z = add(ROWS[i][3]^j*ROWS[i][0] for i,j in A)
                # Use one tag probe for each required tag. Extra pairs at
                # unrelated tags can never beat a single additional root
                # probe when the missing part is a single root; two probes
                # suffice for every vector in the low three coordinates.
                choices = span(ROWS[i][1] for i,j in A)
                price = min(0 if z==v else 1 if z^v in ROOT else 2 for v in choices)
                assert raw+count+price>count*(D-1)
                tested+=1
    return tested


def audit_replay():
    # Only the addressed tag bit enters the displayed recipes, so iterate
    # both values instead of enumerating unrelated bits.
    count=0
    for bits in (0,1,2,3,4,5,6,7,8,20,21):
        for mode in ((False,True) if bits==5 else (False,)):
            maximum=0
            for i,j,l,p,z,v in product(range(9),range(2),range(2),range(32),range(16),range(2)):
                t=v<<(2*i+l)
                result,cost=answer(7,bits,i,j,l,p,z,t,affine=mode)
                r,_,u,d,_=ROWS[i]
                assert result==dot(linear(u,BASIS),p)^v^dot(d^j*r,z)
                maximum=max(maximum,cost)
                count+=1
            assert maximum==minimum(7,bits)[int(mode)]
    print("PASS",count,"replays on parity, z and addressed tag states")


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    audit_table()
    audit_projections()
    assert [minimum(7,b)[0] for b in range(9)]==[729,243,81,27,10,2,2,2,1]
    assert report(7,5)["states_exponent"]==749
    print("PASS",sum(audit_moments(k) for k in range(7,108)),"mixed moment obstructions")
    audit_replay()


if __name__=="__main__":
    main()
