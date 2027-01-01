"""Initial passive observations and a common open-loop rescue. Python >=3.10."""
from functools import cache
from math import inf
from itertools import combinations
from heapq import heappush, heappop

if not __debug__:
    raise RuntimeError("Re-run without -O")
A = ((1,0,3,0,0,2,2),(0,3,0,3,3,1,1),(1,1,3,3,0,0,0),
     (1,1,0,0,3,0,2),(0,2,1,3,0,1,0),(1,0,1,0,0,3,0),
     (2,1,3,0,3,0,1))
TH = (6,6,7,6,6,4,4)
PRICES = (0,3,5,8,2,6,4,1)
ACT = (0,1,2,4,8,16,32,64)
GOAL = 511
START = tuple(511^m for m in range(128) if m.bit_count()<=2)
def sites(mask):
    return ''.join(str(i+1) for i in range(7) if mask>>i&1) or '-'
def free(x):
    z=(x&107)|((x>>7&1)<<2)|((x>>8&1)<<4)
    nxt=sum((sum(v for i,v in enumerate(row) if z>>i&1)>=t)<<j
            for j,(row,t) in enumerate(zip(A,TH)))
    return nxt | ((x&4)<<5) | ((x&16)<<4)
F=tuple(map(free,range(512)))
assert F[-1]==GOAL

def individual():
    edges=[[] for _ in F]
    for x,y in enumerate(F):
        for a,c in zip(ACT,PRICES):
            edges[y|a].append((x,c))
    val=[inf]*511+[0]
    heap=[(0,511)]
    while heap:
        c,y=heappop(heap)
        if c!=val[y]:continue
        for x,w in edges[y]:
            if val[x]>c+w:
                val[x]=c+w
                heappush(heap,(val[x],x))
    return tuple(val)
V=individual()

@cache
def reduce_set(states):
    """Retain minimal states only. A common word succeeds on all their supersets."""
    return tuple(x for x in states if not any(x!=y and x&y==y for y in states))
def minimal(S):
    return reduce_set(tuple(sorted(set(S))))
@cache
def children(S):
    return tuple(minimal(F[x]|a for x in S) for a in ACT)
def word(S,w):
    return {apply(x,w) for x in S}
def apply(x,w):
    for a in w:x=F[x]|ACT[a]
    return x
@cache
def common(S):
    """A* on minimal elements of the candidate set. V is a consistent lower bound."""
    assert len(S)>0
    def h(s):return max(V[x] for x in s)
    if h(S)==inf:return inf,()
    q=[(h(S),0,S,())]
    low={S:0}
    while q:
        _,c,s,w=heappop(q)
        if low[s]!=c:continue
        if s==(511,):
            assert sum(PRICES[j] for j in w)==c and word(S,w)=={511}
            return c,w
        for j,s2 in enumerate(children(s)):
            nc=c+PRICES[j]
            if nc<low.get(s2,inf) and h(s2)<inf:
                low[s2]=nc
                heappush(q,(nc+h(s2),nc,s2,w+(j,)))
    return inf,()

def wait(S,t):
    for _ in range(t):S=tuple(F[x] for x in S)
    return S
def split(S,mask):
    parts={}
    for x in S:parts.setdefault(x&mask,[]).append(x)
    return tuple(tuple(b) for b in parts.values())
def cost(S,t):
    return common(minimal(wait(S,t)))[0]
