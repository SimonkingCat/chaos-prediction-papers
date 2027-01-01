"""Independent one-cell decision trees and linear-cover check. Python 3.10+."""
from functools import cache
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import sys

ALL=(1<<512)-1
CORE=(47,135,316,54,397,406,99,120,464)
OTHER=(29,339,218)
def bits(seq):
    return sum(1<<x for x in seq)
def indices(b):
    while b:
        t=b&-b
        yield t.bit_length()-1
        b-=t
EVEN=tuple(bits(i for i in range(512) if (i&s).bit_count()%2==0) for s in range(512))
BIT=[EVEN[1<<j] for j in range(9)]
BALL=tuple(bits(i for i in range(512) if (i^s).bit_count()<=3) for s in range(512))


def translate(a,x):
    for j in indices(x):
        a=((a&BIT[j])<<(1<<j))|((a&~BIT[j])>>(1<<j))
    return a


def rep(a):
    assert a.bit_count()==128
    return min(translate(a,x) for x in indices(a))


def solutions(a):
    @cache
    def dp(group,d):
        if group.bit_count()<=1:
            return ALL
        if d==0:
            first=next(indices(group))
            ans=ALL
            for x in indices(group):
                ans&=EVEN[x^first]
            return ans
        ans=0
        for m in BIT:
            b=group&m
            if b and b!=group:
                ans|=dp(b,d-1)&dp(group^b,d-1)
        return ans
    out=dp(a,3)
    dp.cache_clear()
    return out


@cache
def cover(targets):
    for i,j in combinations(range(1,512),2):
        if i^j>j and not targets&~(BALL[0]|BALL[i]|BALL[j]|BALL[i^j]):
            return (i,j)
    return None


def read(path):
    unique=set()
    for line in Path(path).read_text().splitlines():
        words=list(map(int,line.split()))
        assert len(words)==8 and all(0<=x<2**64 for x in words)
        a=sum(x<<(64*i) for i,x in enumerate(words))
        unique.add(rep(a))
    return sorted(unique)


ROOT=Path(__file__).resolve().parent
DIGEST='ed0342af0bb2df5077b0f48655ce8cc7e0a6fda3612f632e89ca28fb7ffab15c'


def catalog():
    rows=[int(s,16) for s in (ROOT/'cells.txt').read_text().splitlines()]
    assert sorted(set(rows))==rows and len(rows)==151
    assert sha256(b''.join(a.to_bytes(64,'little') for a in rows)).hexdigest()==DIGEST
    import re
    lean=(ROOT/'Cell92.lean').read_text()
    assert [int(k,16) for k in re.findall(r'0x[0-9a-f]+',lean)]==BIT+[
        ALL^EVEN[p] for p in OTHER]+rows
    return rows


def partitions(groups):
    """Unlabelled. The least unused point determines the next group."""
    through=[[] for _ in range(512)]
    for a in groups:
        for x in indices(a):
            through[x].append(a)
    count=mixed=0
    for a in through[0]:
        for b in through[next(indices(a^ALL))]:
            if a&b:
                continue
            left=ALL^a^b
            for c in through[next(indices(left))]:
                d=left^c
                if d in groups:  # d has size 128, hence c was contained in left
                    count+=1
                    if groups[a] or groups[b] or groups[c] or groups[d]:
                        mixed+=1
    return count,mixed


@cache
def report():
    rows=[]
    for a in catalog():
        assert a==rep(a) and a&1
        orbit={translate(a,x) for x in range(512)}
        assert len(orbit) in (4,16)
        F=solutions(a)
        assert not bits(CORE)&~F and bits(OTHER)&~F
        basis=cover(F)
        assert basis
        rows.append((orbit,F,basis))
    ext=[]
    for n in range(4):
        for extra in combinations(OTHER,n):
            good=[o for o,F,b in rows if not bits(extra)&~F]
            groups={a:len(o)>4 for o in good for a in o}
            assert len(groups)==sum(map(len,good))
            linear=sum(len(o)==4 for o in good)
            count,mixed=partitions(groups)
            ext.append(dict(extra=list(extra),affine=linear,nonlinear=len(good)-linear,
                            cells=len(groups),partitions=count,mixed=mixed))
    modes=[(F.bit_count(),list(b),[t for t in OTHER if F>>t&1])
           for o,F,b in rows if len(o)>4]
    assert len(modes)==2
    # Two upper bounds, independent of classification.
    assert max(min(s.bit_count(),9-s.bit_count()) for s in CORE+OTHER)==4
    span=(0,35,411,35^411)
    assert all(min((s^u).bit_count() for u in span)<=3 for s in CORE+OTHER[1:])
    return dict(core=list(CORE),extensions=ext,exceptional=sorted(modes),
                two_bit_reads=4,three_read_bits=3,three_bit_basis=[35,411,29])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    for path in sys.argv[1:]:
        assert read(path)==catalog()
    stats=report()
    print("151 representatives, digest",DIGEST)
    print("Nonlinear models (accepted, cover, extras)",stats['exceptional'])
    print("extra affine nonlinear cells partitions mixed")
    for row in stats['extensions']:
        print(*row.values())
    print("PASS two bits need four probes, three probes need three bits")
