"""Local implementation of the compressed periodic price recurrence."""
from itertools import product,combinations
from Price import A,B,C,reachable,SINGLE,JOINT
D,E=511,478
# Complete the three unusual single-shock templates. Default tag = lag.
PATCH={
    "Z2": {
        **dict.fromkeys([258, 352, 402], 0),
        **dict.fromkeys([], 1),
        **dict.fromkeys([384, 386, 416, 434, 448, 449, 450, 453, 457, 458, 459, 474, 480, 481, 482, 483, 485, 488, 489, 490, 498, 506], 2),
        **dict.fromkeys([130, 146, 160, 192, 320, 321, 330, 331, 342, 343, 346, 350, 353, 354, 355, 362, 363, 370, 374, 378], 3),
        **dict.fromkeys([2, 18, 32, 50, 64, 65, 66, 68, 69, 70, 72, 73, 74, 82, 96, 97, 98, 104, 128, 256, 288, 463, 471, 478, 479, 487, 491, 495, 502, 503, 927, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 999, 1003, 1005, 1006, 1007, 1011, 1013, 1014, 1015, 1017, 1018, 1019, 1020, 1021], 4),
    },
    "Z1": {
        **dict.fromkeys([352, 402], 0),
        **dict.fromkeys([258, 434, 449, 453, 457, 458, 459, 474, 480, 481, 482, 483, 485, 488, 489, 490, 498, 506], 1),
        **dict.fromkeys([384, 386, 416, 448, 450, 456, 470], 2),
        **dict.fromkeys([130, 146, 160, 178, 192, 193, 194, 197, 201, 202, 203, 207, 214, 215, 218, 222, 224, 225, 227, 229, 233, 234, 235, 242, 250, 320], 3),
        **dict.fromkeys([2, 18, 32, 50, 64, 65, 66, 68, 69, 70, 72, 73, 74, 82, 96, 97, 98, 104, 128, 256, 288, 463, 471, 478, 479, 487, 491, 495, 502, 503, 927, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 999, 1003, 1005, 1006, 1007, 1011, 1013, 1014, 1015, 1017, 1018, 1019, 1020, 1021], 4),
    },
    "Y1": {
        **dict.fromkeys([], 0),
        **dict.fromkeys([384, 386, 402, 416, 434, 448, 449, 453, 456, 457, 458, 459, 474, 480, 481, 482, 483, 485, 488, 489, 490, 498, 506], 1),
        **dict.fromkeys([450, 470], 2),
        **dict.fromkeys([130, 146, 160, 178, 192, 193, 194, 197, 201, 202, 203, 207, 214, 215, 218, 222, 224, 225, 227, 229, 233, 234, 235, 242, 250, 320], 3),
        **dict.fromkeys([2, 18, 32, 50, 64, 65, 66, 68, 69, 70, 72, 73, 74, 82, 96, 97, 98, 104, 128, 256, 288, 463, 471, 478, 479, 487, 491, 495, 502, 503, 927, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 999, 1003, 1005, 1006, 1007, 1011, 1013, 1014, 1015, 1017, 1018, 1019, 1020, 1021], 4),
    },
}
def verify(menu,name,double):
    # D=3. C at D for U,J,T. Extra C copy on D when double.
    # U: dedicated B. J: joined A and B. T: B at D.
    # L: B at D with separate C. V: B at C with separate C.
    g=reachable(menu)
    zero={'Z2':{0:83,1:99},'Z1':{0:83,1:99},'Y1':{0:67,2:83}}.get(name,{0:23,1:119})
    def tags(x):
        if not x:
            return set(zero)
        if double and x in (C,E):
            return {3,4}
        if name in PATCH:
            return {PATCH[name].get(x,x//128%4)}
        if ((name=='U' and x==B) or (name=='J' and x in (A,B)) or
            (name in ('L','V') and x in (C,E)) or (name=='V' and x==B)):
            return {4}
        return {x//128%4}
    def mask(m,o):
        if m in zero:
            return zero[m] if not o&zero[m] else 127
        if m==3:
            return 126 if o&126 in ((126,) if name in PATCH else (122,126)) else 127
        if m!=4 or name=='J':
            return 127
        if name=='U':
            return 122
        # For V, first read site 3, then branch.
        if name=='V' and o&126==122:
            return 126
        return 95 if o&95 in (94,95) else 127
    table={}
    for x,row in g.items():
        for m in tags(x):
            for o,y in row.items():
                u=mask(m,o)
                assert table.setdefault((m,u,o&u),y)==y,(name,m,o,y,x)
    def cost(x,m):
        return mask(m,x&127).bit_count()
    assert sum(cost(0,m) for m in tags(0))<=10
    assert cost(D,3)==mask(3,126).bit_count()==6
    assert tags(C)==tags(E)
    for x in (C,E):
        for m in tags(x):
            assert cost(x,m)==6+(m==3)
    assert cost(A,next(iter(tags(A))))==7
    assert cost(B,next(iter(tags(B))))==dict(U=5,L=6,V=6,T=6,J=7,Z1=7,Z2=7,Y1=7)[name]
    print(len(menu),name,'two laps' if double else 'one lap',len(table),'successor keys')


def spare():
    rows=[v for v in product(range(5),repeat=4) if v[0] not in v[2:]]
    def allowed(v,p):
        if len(set(v))==4:
            return len(p&set(v))==1 and not p&set(v[2:])
        return not p&set(v)
    avail={v:[set(p) for p in combinations(range(5),2) if allowed(v,set(p))] for v in rows}
    for u,v in product(rows,repeat=2):
        a,b,c,d=v
        w=sum(i!=j for i,j in zip(u,(b,a,c,d)))
        for r in avail[u]:
            assert any(len(r-s)<=w for s in avail[v])
        if {len(set(u)),len(set(v))}=={2,4}:
            assert w>=2
    print('PASS zero-row tag transport',len(rows)**2,'pairs')


def two_laps():
    g=reachable(SINGLE)
    r={x for x in g if x>=512}
    for _ in range(4):
        r={y for x in r for y in g[x].values()}
    def clash(x,y):
        return any(g[x][o]%128!=g[y][o]%128 for o in g[x].keys()&g[y].keys())
    extras=[[94,351,223],[351,111,122,378,222,235,239,491],
            [350,503,118,119,374,223,247]]
    for b,block in enumerate(extras):
        colors={127:{0},255:{1},A:{2},D:{3},C:{3,4},B:{b}}
        assert set(block)|colors.keys()<=r
        def possible(i):
            if i==len(block):
                return True
            x=block[i]
            avoid=set().union(*(z for y,z in colors.items() if clash(x,y)))
            for m in set(range(5))-avoid:
                colors[x]={m}
                if possible(i+1):
                    return True
                del colors[x]
            return False
        assert not possible(0)
    print('PASS three two-lap obstructions')


if __name__=='__main__':
    two_laps()
    for menu in (SINGLE,JOINT):
        for name in ['U','J','T','L','V']+(list(PATCH) if menu==SINGLE else []):
            verify(menu,name,False)
            if name in ('L','V'):
                verify(menu,name,True)
    spare()
