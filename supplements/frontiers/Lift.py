"""R88: parity requests, 4 probes versus 5, with raw independent coordinates.

Python 3.10+, no dependencies. The small instance uses 48 raw bits.
The decoder takes only the cache, the request and a binary read callback.
See Lift.md for both lower bounds and the lift for general probe families.
"""
from itertools import combinations, product


# A,B,C,D use two bits apiece. Bit 8 is W. All remaining bits belong to X.
A, B, C, D, W = 3, 12, 48, 192, 256
CHECK = A ^ B ^ D
# (u, first block, switched group, linear offset)
ROWS = ((1, C, B, 0), (2, C, A, 0), (3, C, D, 0), (4, A, B, 0),
        (5, B, A ^ C, 0), (6, A, B ^ C, 0), (7, D, A ^ C, A))


def report(bits=4, independent=True):
    """The example at this width, not a claim of minimum possible width."""
    if type(independent) is not bool:
        raise ValueError("independent must be a boolean")
    if type(bits) is not int or bits < 3 + independent:
        raise ValueError("need >=4 bits (independent), >=3 bits (one relation)")
    h = bits - int(independent)
    n = 48 + 21*(h-3)
    return dict(bits=bits, independent=independent,
                inputs=n-int(not independent), histories_exponent=n-int(not independent),
                probes=n, requests=h+136, online=4, affine=5, nonlinear_gain=1)


def _indices(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def _par(mask):
    return mask.bit_count() % 2


def _block(i):
    length = 13 if i < 3 else 21
    start = 9 + 13*i if i < 3 else 48 + 21*(i-3)
    return ((1 << length)-1) << start


def _pad(i):
    return 15 << (9 + 13*i)


def _linear(mask):
    out = 0
    for i in _indices(mask):
        out ^= _block(i)
    return out


def _quadratic(z):
    a,b,c = [_par(z & mask) for mask in (A,B,C)]
    return b*c + 2*a*c + 4*a*b


def _shifts(r, s):
    for j in combinations(_indices(s), s.bit_count()//2):
        a = r
        while True:
            yield a, sum(1 << i for i in j)
            if not a:
                break
            a = (a-1) & r


def requests(bits=4, independent=True):
    """Each record has (linear target, Y index, R, S, A', B', W mask).
    The last three calibration requests have u=0. Correlated inputs have
    CHECK parity zero and the same coordinate indices as the raw version.
    """
    report(bits, independent)
    for u,r,s,offset in ROWS:
        for a,t in _shifts(r,s):
            for w in ((0,W) if s.bit_count()==2 else (0,)):
                yield (_linear(u)^offset^a^t^w,u,r,s,a,t,w)
    for i in range(3,bits-int(independent)):
        yield (_block(i),1 << i,0,0,0,0,0)
    for i in range(3):
        yield (CHECK ^ _pad(i),0,0,0,0,0,0)


def encode(x, bits=4, independent=True, affine=False):
    """The returned integer fits in exactly the stated bit budget."""
    info = report(bits,independent)
    if type(x) is not int or x < 0 or x.bit_length() > info['probes']:
        raise ValueError("invalid input")
    h = bits-int(independent)
    check = _par(x & CHECK)
    if not independent and check:
        raise ValueError("input violates the prescribed relation")
    y = sum(_par(x & _block(i)) << i for i in range(h))
    return y ^ (0 if affine else _quadratic(x)) ^ (check << h)


def decode(cache, request, read, bits=4, independent=True, affine=False):
    """Return the exact answer. Only read(index) accesses the input."""
    target,u,r,s,a,t,w = request
    check = cache >> (bits-int(independent))

    def probe(mask):
        return sum(read(i) for i in _indices(mask)) % 2

    if not u:
        return check ^ probe(target ^ CHECK)
    result = _par(cache & u)
    if not r:
        return result
    if affine:
        mask = target & 511
        if (mask ^ CHECK).bit_count() < mask.bit_count():
            mask ^= CHECK
            result ^= check
        return result ^ probe(mask)
    # Treat coordinate 7 as toggled by the stored correction.
    first = sum((read(i) ^ (check if i==7 else 0)) << i for i in _indices(r))
    choice = t ^ (s if _par(first) else 0)
    repair = check if (target ^ choice) & 128 else 0
    return result ^ _par(first & a) ^ probe(choice ^ w) ^ repair


def _phi(x):
    # First bit in each of the four two-bit blocks.
    return (x & 1) ^ ((x >> 1) & 2) ^ ((x >> 2) & 4) ^ (3*((x >> 6)&1))


def _planes():
    # All 256 raw masks, paired into 128 classes by the relation.
    counts = []
    for u,r,s,offset in ROWS:
        limit = 2+s.bit_count()//2
        allowed = []
        for v in range(128):
            assert _phi(v) == _phi(v^CHECK)
            distances = [min((v^x).bit_count(),(v^x^CHECK).bit_count())
                         for a,t in _shifts(r,s) for x in (offset^a^t,)]
            if max(distances) <= limit:
                assert _par(u & _phi(v)) == int(u==7)
                allowed.append(v)
        counts.append(len(allowed))
    assert counts == [8,8,8,32,8,8,8]
    for cols in product(range(8),repeat=3):
        def image(u):
            v = 0
            for i in _indices(u):
                v ^= cols[i]
            return v
        assert sum(_par(u & image(u)) for u in range(1,8)) % 2 == 0
    return counts


def _verify_replay():
    count = 0
    for independent in (True,False):
        bits = 3 + int(independent)
        tasks = list(requests(bits,independent))
        assert len(tasks) == len(set(task[0] for task in tasks)) == 139
        for affine in (True,False):
            worst = 0
            for target in tasks:
                # For a main task only the addressed parity of Y matters.
                # A calibration task uses four positions, exhaust those 16 words.
                u = target[1]
                if u:
                    one = _block(next(_indices(u)))
                    xs = (0, one & -one)
                else:
                    start = next(_indices(target[0] ^ CHECK))
                    xs = tuple(j << start for j in range(16))
                for z in range(512):
                    if not independent and _par(z & CHECK):
                        continue
                    for raw in xs:
                        x = z | raw
                        h = encode(x,bits,independent,affine)
                        assert h < (1 << bits)
                        reads = []
                        def read(i):
                            assert 0 <= i < 48
                            reads.append(i)
                            return (x >> i) & 1
                        f = decode(h,target,read,bits,independent,affine)
                        assert f == _par(x & target[0])
                        assert len(set(reads)) == len(reads)
                        worst = max(worst,len(reads))
                        count += 1
            assert worst == (5 if affine else 4)
    return count


def _bounds():
    # The selected h tasks use one basis parity each. Add two calibration
    # requests (one in the correlated version). Only raw X positions counted.
    count = 0
    for h in (3,4,5,6):
        basis = [_block(i) for i in range(h)]
        for subset in range(1 << (h+2)):
            v = _linear(subset & ((1<<h)-1))
            for j in _indices(subset >> h):
                v ^= _pad(j)
            if subset:
                assert v.bit_count() > 3*subset.bit_count()
            if subset & ((1<<h)-1):
                assert v.bit_count() > 4*subset.bit_count()
            count += 1
        assert len(set(basis)) == h
    return count


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    assert report()['requests']==139 and report()['inputs']==48
    assert report(3,False)['inputs']==47
    for b in (4,5,10,30):
        row = report(b)
        tasks = list(requests(b))
        assert len(tasks)==row['requests']
        for affine in (True,False):
            x = (1<<row['inputs'])-1
            h = encode(x,b,True,affine)
            for req in tasks:
                assert decode(h,req,lambda i: x>>i&1,b,True,affine) == _par(req[0]&x)
    print("PASS raw lift, seven local classes",_planes(),"and 512 linear maps")
    print("PASS",_bounds(),"raw-support and mixed moment checks")
    print("PASS",_verify_replay(),"reduced-state replays, 4 vs 5 reads in both models")


if __name__ == '__main__':
    main()
