"""Exact price curves and certificates for the seven-site system, R91."""
from fractions import Fraction as Q
from itertools import combinations
if __package__:
    from .Price import A, B, C, F, SINGLE, JOINT, reachable, label, inspect
else:
    from Price import A, B, C, F, SINGLE, JOINT, reachable, label, inspect

D, E = 511, 478
# Changes relative to the lag assignment in mode Z.
Z = {
    **dict.fromkeys([128, 256, 288, 955, 957, 958, 1017, 1020], 0),
    **dict.fromkeys([320, 927, 943, 959], 1),
    **dict.fromkeys([434, 449, 450, 453, 456, 457, 458, 459, 470, 474, 480, 481, 482, 483, 485, 488, 489, 490, 498, 506, 1018], 2),
    **dict.fromkeys([321, 330, 331, 346, 350, 352, 353, 354, 355, 362, 363, 370, 374, 378], 3),
    **dict.fromkeys([416, 463, 478, 479, 487, 491, 495, 502, 503, 990, 1003, 1014], 4),
}

def tag(x,mode):
    if mode == 'Z':
        return Z.get(x,x//128%4)
    if mode == 'U':
        return 4 if x == B else label(x,4)
    return label(x,mode)


def probe(m,o,mode):
    if mode == 'Z':
        if m == 4 and o & 95 in (94,95):
            return 95
        if (m == 3 and o & 126 == 126) or (m == 0 and o & 126 == 0):
            return 126
        return 127
    if mode == 'U':
        return 122 if m == 4 else inspect(m,o,4)[1]
    return inspect(m,o,mode)[1]


def check(menu):
    g = reachable(menu)
    r = {x for x in g if x>=512}
    for _ in range(4):
        r = {y for x in r for y in g[x].values()}
    assert r == {y for x in r for y in g[x].values()}
    assert len(r) == (125 if menu==SINGLE else 152)

    def clash(x,y):
        assert x in r and y in r
        return any((g[x][o]^g[y][o])&127 for o in g[x].keys() & g[y].keys())

    for u,v,j in [(D,C,95),(D,E,95),(D,463,95),(463,B,94)]:
        for t in [u,v]:
            assert all(clash(x,y) for x,y in combinations([j,j+128,j+256,t],2))
    anchors = [127,255,A,D]
    assert all(clash(x,C) for x in anchors[:3])
    assert all(clash(x,y) for x,y in combinations(anchors,2))
    def sig(x):
        return F[x]&127,F[F[x]]&127
    assert all(sig(x&~i)!=sig(B) for x in anchors[:3] for i in [1,4])
    assert all(sig(D&~(1<<j))!=sig(D) for j in range(1,7))
    if menu==JOINT:
        assert clash(B,127) and clash(B,255)
        assert all(clash(374,x) for x in [127,255,D,C,B])
    modes = {4:(7,6,7,6,7),5:(7,6,6,6,6),6:(7,5,6,6,6),
             0:(7,7,7,7,7),'U':(7,5,7,6,7)}
    if menu==SINGLE:
        modes['Z'] = (7,7,6,6,6)
    for mode,expected in modes.items():
        table = {}
        for x,row in g.items():
            m = tag(x,mode)
            for o,y in row.items():
                mask = probe(m,o,mode)
                assert table.setdefault((m,mask,o&mask),y)==y
                if mask!=127:
                    for u in range(128):
                        if o&mask==u&mask:
                            assert probe(m,u,mode)==mask
        assert tuple(probe(tag(x,mode),x&127,mode).bit_count()
                     for x in (A,B,C,D,E)) == expected
        assert probe(tag(D,mode),126,mode).bit_count()==expected[3]
        assert tag(0,mode)==0 and probe(0,0,mode).bit_count()<=expected[2]
        print(len(menu),'shocks, mode',mode,'exact successor keys',len(table),'reads',expected)
def four_options(p):
    yield 0
    for q in range(2,p+1):
        if q%2==0 or p-q>=3:
            yield q


def four_word(p,q):
    if q==0:
        return [(2,3)]*p
    if q%2==0:
        ds = [1+i%2 for i in range(q)] + [2]*(p-q)
    else:
        assert p>=q+3
        ds = [1]*(p-q-1) + [1+i%2 for i in range(1,q-2)] + [2,2,3,3]
    assert len(ds)==p
    def a(t):
        return next(i for i in (ds[t-1],ds[(t+1)%p],1,2) if i!=ds[t])
    return [(a(t),d) for t,d in enumerate(ds)]


def full_mix(w,menu):
    w = Q(w)
    g = Q(1,3) if w<=Q(1,2) else (2*w/(1+4*w) if menu=='single'
                                   else (1+2*w)/(5+2*w))
    l = Q(2,3) if w<=Q(1,2) else g/w
    return g,l,1-g-l


def solve(k,write,menu='single',period=1):
    w = Q(write)
    if type(k)!=int or k<4 or w<0 or menu not in ('single','joint'):
        raise ValueError('need integer K>=4, nonnegative price and single or joint')
    if period!='full' and (type(period)!=int or period<1):
        raise ValueError('need a positive period or full')
    if k==4:
        if period=='full':
            return max(Q(7),Q(27,4)+w/2)
        return min(max(7+w*q/period,Q(13,2)+w*(period-q)/period)
                   for q in four_options(period))
    if k>=6:
        return Q(6) if period=='full' or period%2==0 else min(Q(7),6+w/period)
    if period=='full':
        return 6+full_mix(w,menu)[0]
    if period==1:
        return min(Q(7),Q(13,2)+w)
    if period==2:
        return min(Q(7),max(Q(13,2),6+w))
    if __package__:
        from .Period import optimum
    else:
        from Period import optimum
    return optimum(w,menu,period)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    for menu in (SINGLE,JOINT):
        check(menu)
    for p in range(1,75):
        for q in four_options(p):
            rows = four_word(p,q)
            assert sum(rows[t-1][1]!=d for t,(a,d) in enumerate(rows))==q
            for t,(a,d) in enumerate(rows):
                old_a,old_d = rows[t-1]
                assert a!=d and (old_d==d or (old_d==a and old_a==d))
    for w in (Q(0),Q(1,10),Q(1,2),Q(3,5),Q(1),Q(20)):
        for menu in ('single','joint'):
            u,l,s = full_mix(w,menu)
            assert min(u,l,s)>=0
            assert max(u,l*w,l/2+s*(1 if menu=='single' else Q(1,2)+w))==u
            print(menu,'write',w,'K5',*[solve(5,w,menu,p) for p in (1,2,'full')])
    print('PASS synchronized row constraints, periodic words and full clock constructions')
