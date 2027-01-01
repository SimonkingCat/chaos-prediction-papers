"""Width b >= 3: exact 8 vs 9 online probes for linear requests.

Standard Python >=3.10. Low bit first. Each W block is a length-5 vector
with prescribed parity, each V block a length-6 vector with prescribed
parity. The probes are individual coordinates of these vectors.
"""
from itertools import combinations_with_replacement, product
from functools import reduce
from operator import xor


# (request mask u, W parity direction r, V parity direction v)
ROWS = ((1,2,4), (2,1,4), (3,3,4), (4,1,2), (5,5,2), (6,6,1), (7,3,5))
COPIES = 7


def report(bits=3):
    if type(bits) is not int or bits < 3:
        raise ValueError("bits must be an integer >= 3")
    n = 8*(bits+1)+1
    copies = COPIES*len(ROWS)
    return dict(bits=bits, block_length=n,
                histories_exponent=bits*n+3+9*copies+8,
                probes=bits*n+11*copies+8,
                requests=2*copies+bits-3+1, online=8, affine=9)


def dot(u,z):
    return (u & z).bit_count() % 2


def parity(x):
    return x.bit_count() % 2


def quadratic(z):
    a,b,c = (z>>i & 1 for i in range(3))
    return b*c + 2*a*c + 4*a*b


def _fill(prefix, length, value):
    return prefix | ((parity(prefix)^value) << (length-1))


def _replay():
    # Exhaust the reduced states of the addressed blocks. For the affine
    # fallback the other full W block is used only via its parity.
    count = 0
    roots = {r for u,r,v in ROWS}
    assert roots >= {1,2} and 4 in {v for u,r,v in ROWS}
    assert {u for u,r,v in ROWS} == set(range(1,8))
    for u,r,v in ROWS:
        assert r and v and r != v and not dot(r,u) and not dot(v,u)
        d = r & v
        for z in range(8):
            assert dot(u,quadratic(z)) == (dot(r,z)*dot(v,z) ^ dot(d,z))
            for suffix in range(16):
                assert parity(_fill(suffix,5,dot(r,z))) == dot(r,z)
        for y,z,low_w,low_v,j in product(range(2),range(8),range(16),range(32),range(2)):
            w = _fill(low_w,5,dot(r,z))
            t = _fill(low_v,6,dot(v,z))
            target = y ^ (w&1) ^ parity(t&7) ^ dot(d^(j*r),z)
            first = parity(w)
            chosen = (t>>3) if first else (t&7)
            nonlinear = (y ^ dot(u,quadratic(z))) ^ (w&1) ^ parity(chosen) ^ (j*first)
            if u==7:
                other = d^(j*r)
                assert other in roots and other != r
                affine = y ^ (w&1) ^ parity(t&7) ^ dot(other,z)
            else:
                assert d==0
                affine = y ^ (parity(w>>1) if j else (w&1)) ^ parity(t&7)
            assert target == nonlinear == affine
            count += 1
    return count


def _untouched():
    # Quotient weight in one W,V pair is at most floor(5/2)+floor(6/2)=5.
    tested = 0
    for weights in combinations_with_replacement(range(1,6),COPIES):
        total = sum(weights)
        assert any(total + 4 - 2*w > 8 for w in weights)
        tested += 1
    return tested


def _external():
    # If the external raw/marked subsets used at j=0 and j=1 differ, their
    # difference is an entire marked block. At most one can differ (2*5>8).
    types = {(5,r) for u,r,v in ROWS} | {(6,v) for u,r,v in ROWS}
    seen = 0
    for u,r,v in ROWS:
        for a0,a1,b0,b1 in product(range(2),repeat=4):
            e0,e1 = 4-3*a0,4-3*a1
            needed = (1^a0^a1)*r ^ (b0^b1)*v
            if needed == 0:
                assert min(e0,e1) <= 1
                seen += 1
            for length,mask in types:
                if mask != needed:
                    continue
                for k in range(length+1):
                    if k<=e0 and length-k<=e1:
                        assert not dot(u,mask)
                        assert min(e0-k,e1-(length-k))<=1
                        seen += 1
    return seen


def _short_lifts():
    # XOR of four one-coordinate-or-empty masks can vanish modulo the
    # all-ones vector only when it vanishes before taking the quotient.
    count = 0
    for length in (5,6):
        for four in product([0]+[1<<j for j in range(length)],repeat=4):
            total = reduce(xor,four)
            if total in (0,(1<<length)-1):
                assert total == 0
            count += 1
    return count


def _clash():
    assert reduce(xor,(dot(u,r&v) for u,r,v in ROWS)) == 1
    for a in range(1,8):
        relevant = [u for u,r,v in ROWS if dot(u,a)]
        assert len(relevant)==4 and reduce(xor,relevant)==0
    for cols in product(range(8),repeat=3):
        def linear(u):
            return reduce(xor,(v for i,v in enumerate(cols) if u>>i & 1),0)
        assert reduce(xor,(dot(u,linear(u)) for u,r,v in ROWS)) == 0
    for omitted,_,_ in ROWS:
        masks = {0}
        for u,_,_ in ROWS:
            if u != omitted:
                masks |= {x^u for x in masks}
        assert masks == set(range(8))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert report(3) == dict(bits=3,block_length=33,histories_exponent=551,
                             probes=646,requests=99,online=8,affine=9)
    assert report(4)["histories_exponent"] == 616
    assert report(4)["requests"] == 100
    for bits in (3,4,5,7,10,100,100000):
        row=report(bits)
        assert row["block_length"] > 8*(bits+1)
    print("PASS widths >=3: 8 vs 9 recipes,",_replay(),"reduced-state checks")
    print("PASS untouched-copy obstruction,",_untouched(),"positive weight profiles")
    print("PASS external interference,",_external(),"admissible switches and fixed choices")
    print("PASS short lifts,",_short_lifts(),"quadruples")
    _clash()
    print("PASS seven directions, 512 linear maps and all seven row deletions")


if __name__ == '__main__':
    main()
