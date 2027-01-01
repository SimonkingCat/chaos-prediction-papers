"""A finite exact synthesis problem for the twelve-request witness.
Optional SAT search only. The standard replay tests the encoding without a solver.
"""
from itertools import combinations
from functools import cache
if __package__:
    from .Nine import EXAMPLE,feasible,bits
else:
    from Nine import EXAMPLE,feasible,bits
import argparse


def clauses(width=9,requests=EXAMPLE,depth=3,groups=4):
    """Group indicators are the first 2**width * groups variables."""
    n=1<<width
    assert 0<=depth<=width and len(requests)==len(set(requests))
    assert all(0<=r<n for r in requests)
    def member(m,x):
        return 1+m*n+x
    anchor=next(((s,t) for s,t in combinations(requests,2)
                 if min(s.bit_count(),t.bit_count())>depth
                 and (s^t).bit_count()>2*depth),None)
    assert groups==4 and anchor
    required=[*anchor]+[r for r in requests if r not in anchor]
    for x in range(n):
        row=[member(m,x) for m in range(groups)]
        yield row
        for i,j in combinations(row,2):
            yield [-i,-j]
    yield [member(0,0)]
    # New groups are named in order of first occurrence.
    for m in range(1,groups):
        for x in range(n):
            yield [-member(m,x)]+[member(m-1,y) for y in range(x)]
    fresh=iter(range(n*groups+1,10**9)).__next__
    for m in range(groups):
        values={s:[fresh() for _ in range(n)] for s in required}
        for s in required:
            @cache
            def active(mask,base):
                return fresh()
            yield [active(0,0)]
            for d in range(depth+1):
                for coords in combinations(range(width),d):
                    mask=sum(1<<i for i in coords)
                    for w in range(1<<d):
                        base=sum(1<<i for j,i in enumerate(coords) if w>>j&1)
                        gate=active(mask,base)
                        if d<depth:
                            choices=[]
                            for i in range(width):
                                k=1<<i
                                if k&mask:
                                    continue
                                pick=fresh()
                                choices.append(pick)
                                for b in (base,base|k):
                                    yield [-pick,active(mask|k,b)]
                            yield [-gate]+choices
                        else:
                            ans=fresh()
                            free=(n-1)^mask
                            v=free
                            while True:
                                x=base|v
                                match= -ans if (x&s).bit_count()%2 else ans
                                # a value variable means correct, not the tree output
                                z=values[s][x]
                                yield [-gate,z,match]
                                yield [-gate,-z,-match]
                                if not v:
                                    break
                                v=(v-1)&free
            for x,z in enumerate(values[s]):
                yield [-member(m,x),z]
            active.cache_clear()
        for s,t in combinations(required,2):
            if min(s.bit_count(),t.bit_count())>depth and (s^t).bit_count()>2*depth:
                for x in range(n):
                    yield [member(m,x),-values[s][x],-values[t][x]]


def solve(budget):
    from pysat.solvers import Solver
    import json
    with Solver(name='cadical195',bootstrap_with=clauses()) as engine:
        print('variables',engine.nof_vars(),'clauses',engine.nof_clauses(),flush=True)
        if budget:
            engine.conf_budget(budget)
        result=engine.solve_limited()
        if result is None:
            print('UNKNOWN',engine.accum_stats())
        elif not result:
            print('UNSAT (solver report, require independent proof verification)')
        else:
            assignment=set(engine.get_model())
            lab=[next(m for m in range(4) if 1+512*m+x in assignment) for x in range(512)]
            assert bits(EXAMPLE)&~feasible(lab)==0
            print('SAT',json.dumps(lab))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solve',action='store_true')
    parser.add_argument('--conflicts',type=int,default=100000)
    args=parser.parse_args()
    if args.solve:
        solve(args.conflicts)
    else:
        def pair(k):
            return next((s,t) for s,t in combinations(EXAMPLE,2)
                        if min((s&~k).bit_count(),(t&~k).bit_count())>3
                        and ((s^t)&~k).bit_count()>6)
        print('balanced on all one-coordinate slices', [pair(1<<j) for j in range(9)])
        size=top=0
        for row in clauses():
            top=max(top,max(map(abs,row)))
            size+=1
        assert (top,size)==(154688,4296225)
        print('R91 witness CNF, variables',top,'clauses',size,'(generation only)')
