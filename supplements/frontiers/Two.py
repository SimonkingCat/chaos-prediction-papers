"""R88 two-bit example. Low bit first. Standard Python >=3.10."""
from itertools import product
from functools import reduce
from operator import xor


def report():
    groups=3*16*83
    return dict(bits=2,inputs=46+123*groups,probes=40+129*groups,
                requests=groups+1,online=40,affine=41,nonlinear_gain=1)


def dot(x,y):
    return (x&y).bit_count()%2


def add(items):
    return reduce(xor,items,0)


def mul(a,b):
    return (a if b&1 else 0) ^ (((a<<1) ^ (7 if a&2 else 0)) if b&2 else 0)


def control(i,z):
    x,y=z%4,z//4
    return (y,x,x^y)[i]


def v(i,u,a):
    def value(z):
        t=z//4 if i==1 else z%4
        return dot(u,mul(a,t) ^ (mul(t,t) if i==2 else 0))
    mask=sum(value(1<<j)<<j for j in range(4))
    assert all(value(z)==dot(mask,z) for z in range(16))
    return mask


R=[tuple(sum(dot(k,control(i,1<<j))<<j for j in range(4))
         for k in range(4)) for i in range(3)]


def types(i):
    cosets=sorted({tuple(sorted(x^r for r in R[(i+1)%3])) for x in range(16)})
    for u in range(1,4):
        for coset in cosets:
            opts=[]
            for a in range(4):
                q=v(i,u,a)
                (gamma,)=[k for k,r in enumerate(R[i]) if r^q in coset]
                opts.append((u,gamma))
            yield 7,opts
    for pivot in range(4):
        yield 4,[(2 if a==pivot else 1,0) for a in range(4)]


def build(i,width,options):
    """One group. Low six coordinates are z,Y then T,w and private bits."""
    start=8
    def chain(n,par):
        nonlocal start
        nodes=[1<<j for j in range(start,start+n-1)]
        start+=n-1
        return nodes+[add(nodes)^par]
    W=sum((chain(8,128^r) for r in R[i][:3]),[])
    F=64^add(w for j,w in enumerate(W) if j%8<width)
    tests=W.copy()
    for a,(u,gamma) in enumerate(options):
        tests.extend(chain(16,64^(u<<4)^v(i,u,a)^R[i][gamma]))
    tests.extend(chain(41,F))
    assert len(tests)==129 and start==129 and add(tests[-41:])==F
    return tests,F


def instance():
    """Stream (group probes, target) across the entire system."""
    for i in range(3):
        for number,(width,options) in enumerate(types(i)):
            tests,F=build(i,width,options)
            for copy in range(83):
                shift=123*((16*i+number)*83+copy)
                def expand(w):
                    return (w&63) | ((w&~63)<<shift)
                yield tuple(map(expand,tests)),expand(F)
    pos=report()["inputs"]-40
    extra=tuple(1<<(pos+j) for j in range(40))
    yield extra,add(extra)


def audit():
    # Check every local recipe symbolically for the private variables.
    n=0
    for i in range(3):
        assert set(R[i])&set(R[(i+1)%3])=={0}
        assert len(list(types(i)))==16
        for w,opts in types(i):
            tests,F=build(i,w,opts)
            controls=[add(tests[k:k+8]) for k in (0,8,16)]
            assert [controls[0]^c for c in controls]==list(R[i][:3])
            front=add(t for k,t in enumerate(tests[:24]) if k%8<w)
            for z,Y in product(range(16),range(4)):
                h=Y^mul(z%4,z//4)
                a=control(i,z)
                u,gamma=opts[a]
                tail=add(tests[24+16*a:40+16*a])
                residual=F^front^tail
                assert residual<64
                assert dot(residual,z+16*Y)==dot(u,h)^dot(gamma,a)
                n+=1
    assert n==3072
    print("PASS",n,"symbolic-private-bit replays, all 48 kinds, each 83 copies")
    for w,weights in ((0,[0,16,16,16]),(7,[9,9,9,21]),(4,[12]*4)):
        A=sum(((1<<w)-1)<<(8*j) for j in range(3))
        assert sorted((A^k).bit_count() for k in (0,0xffff,0xff00ff,0xffff00))==weights
    assert 2*15<min(41,2*16) and 3+12<16 and 2*(40+1)<83
    single=min(41,16+9+32)
    pair=min(2*41,41+single,41+3*16,2*(16+9)+32)
    for mask in range(1,8):
        assert (0,single,single,pair)[mask%4]+40*(mask>>2)>39*mask.bit_count()
    print("PASS private support, weights and 7 mixed bounds",single,pair)
    survivor=[0,0,0]
    for pair in product(range(16),repeat=2):
        for i in range(3):
            def works(a,pivot):
                u=2 if a==pivot else 1
                return pair[u-1]^v(i,u,a) in R[i]
            if not all(any(works(a,b) for a in range(4)) for b in range(4)):
                break
            survivor[i]+=1
    assert survivor==[64,16,0]
    print("PASS 256 possible pairs of linear forms, survivors",survivor)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    audit()
