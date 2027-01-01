"""R92. Exact small-instance solvers for finite clocks and certified full-clock bounds.

Rows are sequences of (binary display encoded as an int, answer, successor).
An answer can also be a nonempty collection of allowed nonnegative integers.
Use the standard library, Python >=3.10. All reported rates are Fraction.
"""
from collections import deque
from functools import cache
from fractions import Fraction as Q
from itertools import product, combinations
from math import lcm


def _int(v, low=0):
    if type(v) is not int or v < low:
        raise ValueError("expected integer >= "+str(low))
    return v


def _q(v):
    if type(v) not in (str,int,Q) or Q(v)<0:
        raise ValueError("expected a nonnegative rational price")
    return Q(v)


def _answers(a):
    if type(a) is int:
        return frozenset((_int(a),))
    if not isinstance(a,(tuple,list,set,frozenset)) or not a:
        raise ValueError("invalid answer set")
    return frozenset(_int(i) for i in a)


def _engine(rows,initial,labels):
    R=tuple(tuple((_int(o),_answers(a),_int(y)) for o,a,y in row) for row in rows)
    K=_int(labels,1)
    n=len(R)
    I=tuple(frozenset(_int(x) for x in g) for g in initial)
    if (not n or not all(R) or any(y>=n for row in R for o,a,y in row)
            or not I or not all(I) or any(x>=n for g in I for x in g)):
        raise ValueError("nonempty rows and initial signals, state indices in range")
    width=max(o.bit_length() for row in R for o,a,y in row)
    starts={}
    for tags in product(range(K),repeat=len(I)):
        if tags[0]!=0:
            continue
        S=tuple(sorted({x*K+m for m,g in zip(tags,I) for x in g}))
        starts.setdefault(S,tags)

    # A node is (bit,zero,one); a leaf is (answer,new_tag).
    @cache
    def trees(displays):
        common=frozenset.intersection(*(allowed for o,allowed in displays))
        results={}
        if common:
            ans=min(common)
            for m in range(K):
                results[tuple((o,m,0) for o,_ in displays)]=(ans,m)
        for bit in range(width):
            left=tuple(z for z in displays if not z[0]>>bit&1)
            right=tuple(z for z in displays if z[0]>>bit&1)
            if left and right:
                for (a,p),(b,q) in product(trees(left),trees(right)):
                    key=tuple(sorted((o,m,r+1) for o,m,r in a+b))
                    results.setdefault(key,(bit,p,q))
        return tuple(results.items())

    @cache
    def actions(S):
        # D contains the intersection of allowed answers for each (tag,display).
        D={}
        for v in S:
            x,m=divmod(v,K)
            for o,a,y in R[x]:
                D[m,o]=D.get((m,o),a)&a
                if not D[m,o]:
                    return ()
        labels=sorted({m for m,o in D})
        options=[trees(tuple(sorted((o,a) for (j,o),a in D.items() if m==j)))
                 for m in labels]
        ans={}
        for choices in product(*options):
            tab=tuple((m,z[1]) for m,z in zip(labels,choices))
            f={(m,o):(k,r) for m,(a,_) in zip(labels,choices) for o,k,r in a}
            arcs=set()
            for v in S:
                x,m=divmod(v,K)
                for o,a,y in R[x]:
                    k,r=f[m,o]
                    arcs.add((v,y*K+k,r,int(m!=k)))
            ans.setdefault(tuple(sorted(arcs)),tab)
        return tuple((tuple(sorted({z for x,z,r,w in arcs})),arcs,tab)
                     for arcs,tab in ans.items())
    return n*K,starts,actions,width


def _join(M,edges,tariffs):
    # One independent maximum per tariff, with a fixed start and a fixed end.
    by={}
    for x,y,r,w in edges:
        by.setdefault(x,[]).append((y,tuple(a*r+b*w for a,b in tariffs)))
    Z={}
    for (i,j),v in M.items():
        for k,c in by[j]:
            s=tuple(x+y for x,y in zip(v,c))
            if (i,k) in Z:
                s=tuple(map(max,s,Z[i,k]))
            Z[i,k]=s
    return Z


def _key(M):
    return tuple(sorted(M.items()))


def _cycles(M):
    # Only used on small matrices at the boundary of a block.
    edges={}
    for (x,y),v in M.items():
        edges.setdefault(x,[]).append((y,v))

    def walk(base,x,path,counts):
        for y,v in edges[x]:
            s=tuple(map(sum,zip(counts,v)))
            if y==base:
                yield path,tuple(Q(x,len(path)) for x in s)
            elif y>base and y not in path:
                yield from walk(base,y,path+(y,),s)
    for x in sorted(edges):
        yield from walk(x,x,(x,),(0,)*len(next(iter(M.values()))))


def _period(M,p):
    vals=list(_cycles(M))
    return tuple((cost[j]/p,loop) for j in range(len(vals[0][1]))
                 for loop,cost in [max(vals,key=lambda z:z[1][j])])


def solve(rows,initial,labels,period=1,write=1,read=1,beta=None):
    """Optimal price. Optional additional worst-write-rate ceiling beta.

    None means infeasible. The nested tuples 'tables' are implementable trees.
    The witness's phase-zero support can conservatively exceed actual reach.
    """
    N,starts,actions,width=_engine(rows,initial,labels)
    p=_int(period,1)
    tariffs=[(_q(read),_q(write))]
    if beta is not None:
        beta=_q(beta)
        tariffs.append((Q(0),Q(1)))
    # All phase-zero invariant supersets, selecting one compatible initial map.
    candidates={}
    for s,tags in starts.items():
        extra=sorted(set(range(N))-set(s))
        for count in range(len(extra)+1):
            for rest in combinations(extra,count):
                candidates.setdefault(tuple(sorted(s+rest)),tags)
    best=None
    for S,tags in candidates.items():
        base={(x,x):(0,)*len(tariffs) for x in S}
        layer={_key(base):(S,base,())}
        for _ in range(p):
            nxt={}
            for T,M,tabs in layer.values():
                for U,edges,tab in actions(T):
                    prod=_join(M,edges,tariffs)
                    nxt.setdefault(_key(prod),(U,prod,tabs+(tab,)))
            layer=nxt
            if not layer:
                break
        for T,M,tabs in layer.values():
            if not set(T)<=set(S):
                continue
            costs=_period(M,p)
            if beta is not None and costs[1][0]>beta:
                continue
            value,loop=costs[0]
            if best is None or value<best["price"]:
                best=dict(price=value,initial=tags,support=S,tables=tabs,
                          boundary_cycle=loop,write_bound=costs[1][0] if beta is not None else None)
                if value==0:
                    return best
    return best

def _scc(G):
    # Small graphs. Mutual reachability by direct searches.
    def reach(x):
        seen={x}
        todo=[x]
        for u in todo:
            for v in G[u]:
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        return seen
    R={v:reach(v) for v in G}
    left=set(G)
    while left:
        root=min(left)
        comp=sorted(v for v in R[root] if root in R[v])
        left.difference_update(comp)
        if len(comp)>1 or root in G[root]:
            yield comp


def _simple(G,comp):
    # Parallel arcs are represented by distinct indices.
    live=set(comp)
    for root in comp:
        stack=[(root,(root,),())]
        while stack:
            x,vs,path=stack.pop()
            for y,arcs in G[x].items():
                if y not in live:
                    continue
                for e in arcs:
                    if y==root:
                        yield path+(e,)
                    elif y>root and y not in vs:
                        stack.append((y,vs+(y,),path+(e,)))
        live.remove(root)


def _linear(rows):
    n=len(rows)
    a=[list(map(Q,row)) for row in rows]
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:
            return None
        a[i],a[j]=a[j],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for j in range(n):
            if i!=j and a[j][i]:
                a[j]=[v-a[j][i]*w for v,w in zip(a[j],a[i])]
    return [r[-1] for r in a]


def _mix(vectors,prices,beta):
    # Minimize the maximum of the first 'prices' coordinates,
    # with each remaining coordinate bounded by beta.
    d=len(vectors[0])
    def le(x,y):
        return all(i<=j for i,j in zip(x,y))
    use=[]
    for i in sorted(range(len(vectors)),key=lambda i:sum(vectors[i])):
        v=vectors[i]
        if beta==0 and any(v[prices:]):
            continue
        if not any(le(vectors[j],v) for j in use):
            use.append(i)
    best=None
    for k in range(1,min(d,len(use))+1):
        for cols in combinations(use,k):
            for eq in combinations(range(d),k):
                if eq[0]>=prices:
                    continue
                system=[[1]*k+[0,1]]
                for i in eq:
                    system.append([vectors[j][i] for j in cols]+
                                  ([-1,0] if i<prices else [0,beta]))
                x=_linear(system)
                if x is None or min(x[:-1])<0 or (best and x[-1]>=best[0]):
                    continue
                values=tuple(sum(vectors[j][i]*weight for j,weight in zip(cols,x))
                             for i in range(d))
                if (max(values[:prices])<=x[-1]
                        and all(v<=beta for v in values[prices:])):
                    best=(x[-1],tuple((j,w) for j,w in zip(cols,x) if w),values)
    return best


def _step(track,edges,B,tariff):
    old=dict(track)
    a,b=tariff
    raw={}
    for x,y,r,w in edges:
        if x in old:
            v=a*r+b*w-old[x]
            raw[y]=max(raw.get(y,v),v)
    g=max(raw.values())
    loss=max(0,g-min(raw.values())-B)
    return tuple(sorted((y,min(B,g-v)) for y,v in raw.items())),g-loss,g


def full(rows,initial,labels,write=1,read=1,beta=None,cap=0,split=True):
    """Full-clock certified interval. cap is measured in the scaled integer units.

    None denotes proven infeasibility. Absent upper endpoint with beta means
    unresolved feasibility. The witnesses list cycle durations as fractions,
    and implementable local tables. See General.md for scheduling and connectors.
    """
    N,starts,actions,width=_engine(rows,initial,labels)
    B=_int(cap)
    a,b=_q(read),_q(write)
    scale=lcm(a.denominator,b.denominator)
    if beta is not None:
        beta=_q(beta)*scale
    lo=hi=None
    stats=[0,0,0]
    for S,tags in starts.items():
        groups=[(x,) for x in S] if split else [S]
        count=len(groups)
        tariffs=[(int(a*scale),int(b*scale))]*count
        if beta is not None:
            tariffs += [(0,scale)]*count
            groups=groups+groups
        start=tuple(tuple((x,0) for x in g) for g in groups)
        todo=[start]
        idx={start:0}
        G={}
        E=[]
        for state in todo:
            u=idx[state]
            G[u]={}
            support=tuple(sorted({x for track in state for x,c in track}))
            used=set()
            for _,edges,table in actions(support):
                dest,L,U=zip(*(_step(track,edges,B,t) for track,t in zip(state,tariffs)))
                key=dest,L,U
                if key in used:
                    continue
                used.add(key)
                if dest not in idx:
                    idx[dest]=len(todo)
                    todo.append(dest)
                v=idx[dest]
                G[u].setdefault(v,[]).append(len(E))
                E.append((u,v,L,U,table))
        stats[0]+=len(G)
        stats[1]+=len(E)
        if beta==0:
            # Zero asymptotic budget permits finite connecting paths which
            # themselves use writes. Keep the original components.
            safe={u:{v:[e for e in es if not any(E[e][2][count:])] for v,es in adj.items()}
                  for u,adj in G.items()}
        for comp in _scc(G):
            pools=({}, {})
            for cycle in _simple(safe if beta==0 else G,comp):
                stats[2]+=1
                for i in (0,1):
                    vec=tuple(Q(sum(z),len(cycle)) for z in
                              zip(*(E[e][i+2] for e in cycle)))
                    pools[i].setdefault(vec,cycle)
            for i,pool in enumerate(pools):
                if not pool:
                    continue
                data=_mix(list(pool),count,beta)
                if data is None:
                    continue
                cost,weights,values=data
                cost/=scale
                if i==0:
                    lo=cost if lo is None else min(cost,lo)
                elif hi is None or cost<hi:
                    hi=cost
                    cycles=list(pool.values())
                    witness=dict(initial=tags,states=tuple(todo),
                                 edges=tuple((u,v,table) for u,v,L,U,table in E),
                                 mix=tuple((f,cycles[j]) for j,f in weights),
                                 rates=tuple(v/scale for v in values))
    if lo is None:
        assert hi is None
        return None
    assert hi is None or lo<=hi
    return dict(lower=lo,upper=hi,exact=lo==hi,
                stats=tuple(stats),scale=scale,witness=witness if hi is not None else None)


def determinant(order,edges):
    """Expand det(I-z A(u,v)). Edge tuples are source,target,reads,writes."""
    G=[[(x,0,0,0)] for x in range(order)]
    for x,y,r,w in edges:
        G[x].append((y,1,r,w))
    terms={(0,0,0,0):1}
    for row in G:
        out={}
        for (used,d,r,w),a in terms.items():
            for y,e,j,k in row:
                if used>>y&1:
                    continue
                sign=(-1)**(e+(used>>(y+1)).bit_count())
                q=(used|(1<<y),d+e,r+j,w+k)
                out[q]=out.get(q,0)+a*sign
        terms={k:v for k,v in out.items() if v}
    return {(d,r,w):a for (used,d,r,w),a in terms.items()}

def schedule(horizon,write=1):
    """Three fixed histories, two tags. Return consecutive block lengths and assignments.

    For every prefix, the excess 3*maxcost - 2*time is at most
    ceil(sqrt(2*write*horizon))+5*write+3.
    """
    from math import isqrt,ceil
    T=_int(horizon,1)
    w=_q(write)
    if w<=0:
        raise ValueError("strictly positive write price required")
    root=isqrt(ceil(2*w*T))
    B=root+int(root*root<2*w*T)+2*w
    def fluid():
        yield 1,B/3
        yield 2,2*B/3
        length=B
        i=0
        while length>=2*w:
            yield i,length
            length-=w
            i=(i+1)%3
    used=[Q(0)]*3
    tags=[0,1,0]
    left=T
    plan=[]
    for i,L in fluid():
        assert tags.count(tags[i])==1
        run=min(left,ceil(used[i]+L)-ceil(used[i]))
        used[i]+=L
        if run:
            plan.append((run,tuple(tags)))
        left-=run
        if not left:
            break
        tags[(i+2)%3]^=1  # switch the new singleton's partner to the old singleton
    assert not left
    return tuple(plan)


def peak(plan,write=1):
    """Maximum, over all nonempty prefixes, of 3*price-2*time."""
    w=_q(write)
    credit=[Q(0)]*3
    high=Q(0)
    for j,(L,tags) in enumerate(plan):
        nxt=plan[min(j+1,len(plan)-1)][1]
        for i in range(3):
            r=int(tags.count(tags[i])==2)
            credit[i]+=L*(3*r-2)+3*w*(tags[i]!=nxt[i])
            high=max(high,credit[i])
    return high


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    from random import Random
    from math import isqrt
    rng=Random(92)
    for n in range(1,6):
        for _ in range(12):
            edges=[(x,rng.randrange(n),rng.randrange(4),rng.randrange(2))
                   for x in range(n) for j in range(2)]
            terms=determinant(n,edges)
            for a,b in ((1,0),(0,1),(2,3),(5,2)):
                M={}
                for x,y,r,w in edges:
                    M[x,y]=(max(a*r+b*w,M.get((x,y),(0,))[0]),)
                assert max(Q(a*r+b*w,d) for d,r,w in terms if d)==_period(M,1)[0][0]
    print("PASS 240 joint-price determinant versus closed paths checks")
    # Overlapping signals, two permitted answers and a dependent third sensor.
    R=[[(0,{1,2},0),(3,2,1)],[(0,{2,3},0),(5,2,1)]]
    assert solve(R,[[0],[0,1]],1)["price"]==0
    assert solve([[(0,0,0),(0,1,0)]],[[0]],2) is None
    assert full([[(0,0,0),(0,1,0)]],[[0]],2) is None
    alt=[[(0,0,1)],[(0,1,0)]]
    for p in range(1,6):
        assert solve(alt,[[0]],2,p,write="3/2")["price"]==Q(3*(p%2),2*p)
    assert solve(alt,[[0]],2,beta=0) is None
    assert full(alt,[[0]],2,beta=0)["upper"]==0
    # Uncertain successors. One tag and all labels active in one track.
    reach=[[(1<<i,i,j) for j in range(3)] for i in range(3)]
    mixed=full(reach,[[0,1,2]],1,cap=2,split=False)
    assert mixed["exact"] and mixed["upper"]==2
    print("PASS overlapping constraints, alternating clocks and uncertain successors")
    R=[[(1<<i,i,i)] for i in range(3)]
    I=[[i] for i in range(3)]
    for p in range(1,9):
        assert solve(R,I,1,p)["price"]==2-Q(p//3,p)
    f=full(R,I,1)
    assert f["exact"] and f["upper"]==Q(5,3)
    assert solve(R,I,2,beta=0)["price"]==1
    f=full(R,I,2,beta=0)
    assert f["exact"] and f["upper"]==Q(2,3)
    print("PASS three histories, zero write-rate limit, 1 tag 5/3, 2 tags 2/3")
    for w in (Q(1,7),Q(1),Q(5,3),Q(10)):
        for t in (1,2,7,31,100,10000):
            blocks=schedule(t,w)
            assert sum(d for d,_ in blocks)==t
            D=peak(blocks,w)
            assert 2*w*t<=D*D+6*w*D and D<=isqrt(int(2*w*t))+5*w+4
        print("10000 dates, write",w,"worst scaled prefix excess",D)
    print("PASS 24 prefix plans and quadratic bounds")


if __name__=='__main__':
    main()
