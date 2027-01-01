"""Exact local proof that later losses of Q are at most twice any earlier loss."""
from itertools import product

F = (0, 0, 0, 0, 1, 2, 2)
WEIGHT = {}
for word in "000120 000212 000221 000222 001001 001211 001212 002200 010011 011001 011011 011122 012111 022101 100111 100122 101110 110122 111011 111122 111210 112100 121011 121100 121101 122101 122111 210000 210001 210002 210122 211000 212100 221000 221001 222111".split():
    WEIGHT[tuple(map(int,word))] = 1
for word in "000100 000110 000112 000122 001111 001121 002100 002110 011000 011111 011200 011222 012211 012221 012222 100121 101121 101210 110012 111001 111111 111112 112210 120000 120001 121000 121001 121111 210012 211012 211111 212000 212110 221012 221111 222100".split():
    WEIGHT[tuple(map(int,word))] = 2
for word in "000021 000022 000111 000121 001101 012000 100021 100022 100100 101000 101111 110011 111000 210011 211011 220002 221011 222101 222110".split():
    WEIGHT[tuple(map(int,word))] = 3
for word in "000101 000200 011101 012101 111101 122000 222000".split():
    WEIGHT[tuple(map(int,word))] = 4
for word in "120002".split():
    WEIGHT[tuple(map(int,word))] = 5


def shrink(w):
    return tuple(F[a+b+c] for a,b,c in zip(w,w[1:],w[2:]))


def q(w):
    return w[1] + int(w[:3] == (2,1,2))


def local(w):
    x, y = w[1:-1], shrink(w)
    d = q(x)-q(y)
    b, c = WEIGHT.get(x,0), WEIGHT.get(y,0)
    return 2*d-b, b-4*d, c-b


def verify():
    u = set(product(range(3),repeat=6))
    for t in range(3):
        edges = [x+z for x in sorted(u) for z in product(range(3),repeat=2)
                 if (x+z)[1:-1] in u and (x+z)[2:] in u]
        new = set(map(shrink,edges))
        if not (new <= u):
            raise ValueError('outer language',t)
        if t < 2:
            u = new
    nodes = {v for w in edges for v in (w[:-1],w[1:])}
    print('From time 2:', len(u),'six-letter words,',len(edges),'edges')
    for k,label in enumerate(('2 drop Q <= B','B <= 4 drop Q','next B <= B')):
        v = dict.fromkeys(nodes,0)
        arcs = [(w[:-1],w[1:],local(w)[k]) for w in edges]
        for _ in range(len(v)):
            z = v.copy()
            for a,b,d in arcs:
                z[b] = max(z[b],v[a]+d)
            if z == v:
                break
            v = z
        if not all(v[a]+d <= v[b] for a,b,d in arcs):
            raise ValueError(label)
        print(label,'PASS, max potential',max(v.values()))



from pathlib import Path
from functools import lru_cache
HERE = Path(__file__).resolve().parent
N, B, V = 100000000, 997, 248
tiers = [tuple(map(int, s.split())) for s in (HERE/"tiers.txt").read_text().splitlines()]


def slopes():
    # Contributions centered on the fifth symbol of a nine-symbol window.
    arcs = []
    for x in product(range(3), repeat=9):
        y = shrink(x)
        z = shrink(y)
        t = shrink(z)
        u, w, v = 2*y[3]-3, 2*z[2]-3, 2*t[1]-3
        p = int(z[1:4] == (2, 1, 2))
        q2, q3 = z[2]+p, q(t)
        r = 24*(2-q2)+9*(1-2*p)+8*(q2-q3)
        vals = (-12*w-r, 9*w-r, 51*w-r-70*u, 42*u-33*w-r,
                13*w-r-4*v, -8*w-r-4*v, 42*v-54*w-r)
        def index(word):
            k = 0
            for a in word:
                k = 3*k+a
            return k
        arcs.append((index(x[:-1]), index(x[1:]), vals))
    for j in range(7):
        potential = [0]*6561
        for _ in range(40):
            old = potential.copy()
            for a, b, vals in arcs:
                potential[b] = max(potential[b], old[a]+vals[j])
            if old == potential:
                break
        assert all(potential[b] >= potential[a]+vs[j] for a, b, vs in arcs), j
    print("PASS seven initial inequalities on 19683 arcs")


def headers(budget, denominator):
    # For each next sample, prefix the suffix counts by increasing cap.
    A = [[1]*(budget+1) for _ in range(budget+1)]
    for j in range(26, -1, -1):
        unit = 1 << j
        row = [0]*(budget+1)
        new = []
        for i in range(budget+1):
            if (i*denominator+unit-1)//unit*unit < (i+1)*denominator:
                suffix = A[min(budget, 2*i+1)]
                for b in range(i, budget+1):
                    row[b] += suffix[b-i]
            new.append(row.copy())
        A = new
    return A[budget][budget]


def upper():
    a = headers(143, 5555556)
    b = headers(73, 1351352)
    assert (a,b) == (521377663230599430853584, 213647596609979234)
    codes = [1]*4
    for _ in range(4, 552):
        codes.append(codes[-1]+codes[-4])
    starts = [0, 516, 531, 537, 543, 546, 549]
    ends = [515, 530, 536, 542, 545, 548, 551]
    widths = [10**6]
    base = 150000000
    for t in starts[1:]:
        r = 4415784111-t*8000000
        area = 0
        for k in range(100):
            low = 2000001*k-base
            high = low+2000000
            if -12*high > r or 9*low > r:
                continue
            lo = max((-r)//12, low)
            hi = min(r//9, high)
            u0 = (51*lo-r)//70
            u1 = (33*hi+r)//42
            z0 = (max(0, 13*lo, -8*hi)-r)//4
            z1 = (54*hi+r)//42
            i, j, f, g = [(base+v)//2000001 for v in (u0,u1,z0,z1)]
            assert 0 <= i <= j < 100 and 0 <= f <= g < 100
            area += (j-i+1)*(g-f+1)
        widths.append(area)
    assert widths == [1000000, 5066, 1288, 565, 179, 82, 27]
    size = a*b*sum(area*codes[e] for area,e in zip(widths, ends))
    assert 2**398 < size < 2**399
    print("PASS headers", a, b, "bin counts", widths, "bits", (size-1).bit_length())


def rates():
    seeds = {}
    for line in (HERE/"seeds.txt").read_text().splitlines():
        word, v, t, amp = line.split()
        v,t,amp = int(v),int(t),int(amp)
        s = tuple(map(int, word))
        assert 0 < v < len(s) and set(s) <= {0,1,2}
        for j in range(1, t+1):
            s = shrink(s[-1:]+s+s[:1])
            if j == v:
                assert sum(s) == amp
        assert not sum(s)
        seeds[t] = (v, amp, len(s))
    assert len(tiers) == 74
    for i,(t,p,n,w,h,c,k) in enumerate(tiers):
        v = tiers[i+1][0] if i+1 < 74 else 1
        assert 1 <= v < t <= N and min(p,n,w,h)>0 and 0 <= c < V and k>=0
        if t <= 26:
            v0, amp, length = seeds[t]
            assert v0 == v and k == 0 and (p*length+2)*B <= N*w and (p-2)*amp > 2000030
        else:
            assert t%2 == 0 and p*(t+2)*B <= N*w and 2*p*(t-v)>2000030
    print("PASS physical lengths and separations")



def generate():
    rows = []
    debt = [[0]*74]
    for i,tier in enumerate(tiers):
        t,p,n,w,h,c,k = tier
        branch = 36 <= i < 63
        new = [[0]*74 for _ in range(5 if branch else 1)]
        risk = [max(0,c*N-p*max(0,t-2-2*u)*(V-1)) for u,*_ in tiers]
        gates = []
        for s,old in enumerate(debt):
            gates.append((old[i]+N-1)//N)
            for b in range(k+1):
                target = min(4,max(0,s-1)+b) if branch else 0
                for j in range(i+1,74):
                    new[target][j] = max(new[target][j],old[j]+b*risk[j])
        rows.append((tier,branch,gates,debt))
        debt = new
    return rows


import numpy as np

def replay():
    data = generate()
    prev = [np.ones((B+1,V),dtype=object)]
    tables = tests = peak = 0
    for idx in reversed(range(len(data))):
        (t,p,n,w,h,c,k),fork,gates,debts = data[idx]
        v = data[idx+1][0][0] if idx+1<len(data) else 1
        ans = []
        for s,gate in enumerate(gates):
            assert gate*N >= debts[s][idx] and gate*N < debts[s][idx]+N
            if h+gate < V:
                assert n*(2*t+1)*(V-1) <= h*N and n*(t-v) > 2000030

            def col(b):
                return prev[min(4,max(s-1,0)+b) if fork else 0]

            acc = col(k).copy()
            for i in range(w,B+1,w):
                acc[i:i+w] += acc[i-w:min(i,B+1-w)]
            for b in reversed(range(k)):
                nxt = col(b).copy()
                nxt[w:,:V-c] += acc[:-w,c:]
                acc = nxt
            neg = col(0).copy()
            for z in range(gate+h,V,h):
                part = neg[:,z-h:min(z,V-h)]
                acc[:,z:z+h] += part
                neg[:,z:z+h] += part
            peak = max(peak,acc.max())
            for i in {0,max(0,min(B,w-1)),min(B,w),B//2,B}:
                for z in {0,V-1,V-1-c,min(V-1,h+gate),min(V-1,h+gate-1)}:
                    pos = sum(col(min(q,k))[i-q*w,z+min(q,k)*c] for q in range(i//w+1)
                              if z+min(q,k)*c < V)
                    sub = sum(col(0)[i,z-q*h] for q in range(1,1+(z-gate)//h))
                    assert acc[i,z] == pos+sub, (idx,s,i,z)
                    tests += 1
            ans.append(acc)
            tables += 1
        prev = ans
    value = prev[0][B,0]
    print(len(data),"tiers,",tables,"tables of",(B+1)*V,"cells,",tests,"direct sums PASS")
    print("largest final cell in any table",peak,"width",peak.bit_length())
    print("root",value,"necessary bits",(value-1).bit_length())
    assert value == 10019238758016811979166675
    assert peak < 2**96 and 2**83 < value < 2**84
    return value

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    verify()
    slopes()
    upper()
    rates()
    replay()
