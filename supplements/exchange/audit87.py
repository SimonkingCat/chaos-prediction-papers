"""Cross-check complete algorithms and independent constructions, -B and no -O."""
from Circuits import Circuit, positions, all_scalar, constants3
from Transfers import Transfer
from Independent87 import independent
from exchange87 import shared, graph


def tables():
    truth = independent()
    raw = constants3()
    senders = {}
    for X in range(1,256):
        prices = all_scalar(Circuit(X,raw))
        for Y in prices[0]:
            senders[X,Y] = tuple(s[Y] for s in prices)
    assert set(senders)==set(truth)
    for Y in range(256):
        actions = [1<<((Y>>i)&1) for i in range(8)]
        a = Transfer([actions],raw)
        for X in range(1,256):
            if Y & ~X:
                continue
            d0 = a.depth(X)
            d1 = min(max(a.depth(X & w),a.depth(X & ~w)) for w in raw)
            assert (*senders[X,Y],d0,d1)==truth[X,Y]
    print("PASS 6560 partial scalar tasks, 3 sender costs + 2 adaptive depths each")
    for X in (255,127,0b01010110,0b10000001):
        m = Circuit(X,raw)
        for Y in (232,150,0,170):
            acts = [1<<((Y>>i)&1) for i in range(8)]
            for b,g in enumerate(senders[X,Y&X],1):
                a = m.encoder(acts,b,g)
                assert a is not None and len(a['program'])==g
                pool = m.replay(a['inputs'],a['program'])
                assert set(a['send'])<=pool
                for key,S in m.cells(a['send']).items():
                    assert all((1<<a['actions'][key])==acts[i] for i in positions(S))
    assert Circuit(7,[1]).encoder([3,5,6],0,0) is None
    assert Circuit(7,[1]).encoder([3,5,6],1,0) is not None
    assert Circuit(7,[1,2]).encoder([1,2,4],2,1,labels=2) is None
    assert Circuit(7,[1,2]).encoder([1,2,4],2,0,labels=3) is not None
    assert Circuit(7,[1,2]).encoder([1,2,4],2,1,reads=1) is None
    print("PASS 48 decoder replays and joint-action/read/label constraints")


def workload():
    raw = [sum(1<<i for i in range(16) if i>>j & 1) for j in range(4)]
    a,b,c,d = raw
    targets = [(a&b)^c,(a&b)^d]
    total = tested = 0
    # Keep all the landmark rows even when raw inputs are correlated.
    for domain in (65535,65535^1^16^256^4096,65535^(1<<13)^(1<<14)):
        m = Circuit(domain,raw)
        rows = []
        for h,pre,post in m.portfolios(targets,2,2,2):
            assert set(h) <= m.replay(raw,pre)
            for target,prog in zip(targets,post):
                assert m.norm(target) in m.replay([*raw,*h],prog)
            rows.append((len(h),len(pre),tuple(map(len,post))))
        total += len(rows)
        for bcap in range(3):
            for g in range(3):
                for weights in ((1,1),(1,3),(100,2),(3,4)):
                    T = shared(2,weights,bcap,g)
                    candidates = [ (max(ds),sum(u*v for u,v in zip(ds,weights)),p)
                                   for count,p,ds in rows if count<=bcap and p<=g ]
                    assert T["peak_optimum"]==min(x for x,_,_ in candidates)
                    assert T["min_online"]["online"]==min(x for _,x,_ in candidates)
                    assert T["min_paid"]["total"]==min(x+p for _,x,p in candidates)
                    tested += 1
    print("PASS",total,"cached sets with exact residual programs,",tested,"weighted comparisons")
    assert shared(60,[1]*8,1,59)['net_saved']==413
    assert shared(60,[1]*8,1,59)['min_paid']['total']==67
    assert shared(60,[100,1],1,60)['min_paid']['total']==62
    assert shared(60,[100,1],1,60)['peak_optimum']==1
    assert shared(60,[1,1],2,61)['min_online']['online']==0
    assert shared(4,[3,2,1],4,6)['min_online']['online']==0
    assert [graph([8,4,2],85,j)['gates'] for j in range(14,19)]==[82,74,70,68,67]
    print("PASS large formulas and boundary cases")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError('run without -O')
    tables()
    workload()
