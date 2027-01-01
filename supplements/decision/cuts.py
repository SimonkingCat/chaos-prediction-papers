from reverse import *
from collections import Counter
def bits(m):
    while m:
        yield m&-m
        m&=m-1
def small(sets):
    out=[]
    for s in sorted(set(sets),key=lambda s:(s.bit_count(),s)):
        if not any(x&s==x for x in out):
            out.append(s)
    return out
def dual(edges):
    covers=[0]
    for e in small(edges):
        covers=small(y for x in covers for y in ([x] if x&e else (x|b for b in bits(e))))
    return covers

def from_bits(m):
    return tuple(START[b.bit_length()-1] for b in bits(m))

def fails_at(U,S):
    out={}
    for m,(c,w) in U.items():
        fail=sum(1<<i for i,x in enumerate(S) if not (m>>x&1))
        out[fail]=min(out.get(fail,inf),c)
    return out

def verify_catalog(U):
    """Independent finite witness check for *all* common open-loop words."""
    assert U[1<<511]==(0,())
    ordered=sorted(U,key=lambda m:U[m][0])
    for S,(cost0,w) in U.items():
        y=list(range(512))
        for j in w:y=[F[x]|ACT[j] for x in y]
        assert S==sum(1<<x for x,z in enumerate(y) if z==511)
        assert cost0==sum(PRICES[j] for j in w)
        for j,a in enumerate(ACT):
            p=sum(1<<x for x,z in enumerate(F) if S>>(z|a)&1)
            if p:
                i=next(Z for Z in ordered if p&Z==p)
                assert U[i][0]<=cost0+PRICES[j]
    assert tuple(min((v for Z,(v,_) in U.items() if Z>>x&1),default=inf)
                 for x in range(512))==V

def cuts(U):
    history={}
    orders=[]
    for t in range(514):
        S=wait(START,t)
        if S in history:
            assert (t,history[S])==(15,13)
            break
        history[S]=t
        costs=fails_at(U,S)
        max_order=0
        last=[]
        histogram={}
        for b in sorted(set(costs.values())):
            sets=small([m for m,c in costs.items() if c<=b])
            if last==sets:continue
            last=sets
            H=dual(sets)
            assert dual(H)==sets
            max_order=max([max_order]+[k.bit_count() for k in H])
            histogram[b]=dict(sorted(Counter(k.bit_count() for k in H).items()))
            if t==0 and b==24:
                assert histogram[b]=={3:121,4:677,5:162}
                print('B=24 exact minimum conflicts by size',histogram[b])
            if t==0 and b==28:
                X=from_bits(H[-1])
                assert len(X)==7 and cost(X,0)>28
                assert all(cost(y,0)<=28 for y in combinations(X,6))
                print('B=28 seven-scenario witness', [sites(511^x) for x in X],
                      'cost',cost(X,0),'deletions',[cost(y,0) for y in combinations(X,6)])
        orders.append(max_order)
    assert orders==[7,5,5,5,4,4,3,2,2,2,2,2,2,2,2]
    print('maximum conflict sizes over every budget, t=0..14, t=15 repeats t=13',orders)

def predicted(S):
    vals=[V[x] for x in S]
    return max(vals)-min(vals)
@cache
def adapt(S,t,k):
    best=cost(S,t)
    if k and best:
        for m in ACT[1:]:
            kids=split(S,m)
            if len(kids)>1:
                best=min(best,max(adapt(q,t,k-1) for q in kids))
    return best

def frontier(U):
    fixed=[]
    adaptive=[]
    for t in range(4):
        S=wait(START,t)
        costs=fails_at(U,S)
        d={}
        for m in range(128):
            cell=split(START,m)
            e=max(map(predicted,cell))
            v=max(cost(q,t) for q in cell)
            for q in cell:
                mask=sum(1<<START.index(x) for x in q)
                a=min((c for M,c in costs.items() if M&mask==0),default=inf)
                b,w=common(minimal(wait(q,t)))
                assert a==b and (b==inf or word(wait(q,t),w)=={GOAL})
            d[m]=(v,e)
        table=[]
        for k in range(8):
            choices=[m for m in d if m.bit_count()==k]
            v=min(d[m][0] for m in choices)
            table.append(v)
            if k<=4 and t<=2:
                print('wait',t,'fixed',k,'value',v,'optima',
                      [sites(m) for m in choices if d[m][0]==v])
        if t==0:
            assert [sites(m) for m,(v,e) in d.items() if m.bit_count()==3 and e==10]==['234','246']
            assert min(e for m,(v,e) in d.items() if m.bit_count()==3)==10
            assert min(v for m,(v,e) in d.items() if m.bit_count()==3 and e==10)==22
            assert min(e for m,(v,e) in d.items() if m.bit_count()==3 and v<=18)==12
            print("tight three-sensor tradeoff",[(sites(m),e//2,v) for m,(v,e) in d.items()
                                                 if m.bit_count()==3 and (v==18 or e==10)])
        fixed.append(table)
        adaptive.append([adapt(START,t,k) for k in range(8)])
    assert fixed==[[36,26,22]+[18]*5,[41,35]+[24]*6,[inf,45,38,32]+[31]*4,[inf]*8]
    assert adaptive==[[36,26]+[18]*6,[41,35]+[24]*6,[inf,45,37]+[31]*5,[inf]*8]
    print('adaptive readings at the initial date only',adaptive)
    for r,s in zip(adaptive,fixed):
        for a,f in zip(r,s):assert a<=f
    for k in range(8):
        a,b=([q[k] for q in table] for table in [adaptive,fixed])
        area=sum(min(v,61)-min(u,61) for u,v in zip(a,b))
        assert area==sum(sum(1 for u in a if u<=c)-sum(1 for v in b if v<=c)
                         for c in range(61))
        print('budget-window area gained by adaptive probes at k =',k,area)

def examples():
    for losses,t,expected in [([24,40,64],0,[12,14,2,16,14,16,26]),([72,80],2,[26,31,inf])]:
        S=[511^m for m in losses]
        vals=[]
        for i in range(1,len(S)+1):
            for b in combinations(S,i):
                c,w=common(minimal(wait(b,t)))
                vals.append(c)
                print('forced waits',t,'inactive',list(map(lambda x:sites(511^x),b)),c,w)
        assert vals==expected
if __name__=='__main__':
    U=reverse()
    verify_catalog(U)
    print(len(U),'witness masks with exact backward coverage')
    examples()
    cuts(U)
    frontier(U)
