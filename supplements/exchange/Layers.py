"""Layered probes: shared preprocessing, bounded labels and private online trees.
Exponential exact routine for small finite tasks. Standard Python only.
"""
from functools import cache
from itertools import product
from math import inf

if __package__:
    from .Transfers import Transfer, _audit, _nat
else:
    from Transfers import Transfer, _audit, _nat


class Leaves(Transfer):
    """Restrict the subset-transfer matrix to unions of whole pre-read cells.

    The online tree can split a pre-read cell, even though a message cannot.
    Therefore recomputing online probe transitions on quotient rows is wrong.
    """
    def __init__(self, original, partition):
        self.n = len(partition)
        self.full = (1<<self.n)-1
        union = [0]
        for cell in partition:
            if not cell or cell & union[-1]:
                raise ValueError('expected a partition')
            union += [x|cell for x in union]
        if union[-1] != original.full:
            raise ValueError('omitted history')
        self.worst = tuple(original.worst[x] for x in union)
        self.layers = tuple(tuple(t[x] for x in union) for t in original.layers)


def choices(t,p,pre=None):
    """All fully refined leaf partitions achievable in p tests, with a tree.
    Nodes are (probe mask, zero subtree, one subtree). Leaves are row masks.
    """
    _nat(p)
    tests = t.probes if pre is None else tuple(t._mask(w) for w in pre)

    @cache
    def visit(S,left):
        parts = {}
        if left:
            for w in tests:
                a,b = S & ~w,S & w
                if not a or not b:
                    continue
                for x,l in visit(a,left-1).items():
                    for y,r in visit(b,left-1).items():
                        parts.setdefault(tuple(sorted(x+y)),(w,l,r))
        return parts or {(S,): S}

    return visit(t.full,p)


def optimal(t,p,b,pre=None):
    """Return the best depth, a generating tree, leaf labels and online cells.
    None means no finite depth suffices. Extra allowed pre-reads may be used.
    """
    _nat(b)
    best = None
    for leaves,tree in choices(t,p,pre).items():
        L = Leaves(t,leaves)
        cap = 1<<min(b,p,len(leaves))
        for d in sorted(set(L.worst)):
            if d==inf or (best is not None and best['depth']<=d):
                break
            paths = L.parts(d)
            if not any(paths[:cap+1]):
                continue

            @cache
            def recover(S,slots):
                if not S:
                    return ()
                if not slots:
                    return None
                block = S
                while block:
                    if block&(S&-S) and L.worst[block]<=d:
                        part = recover(S^block,slots-1)
                        if part is not None:
                            return (block,*part)
                    block = (block-1)&S
                return None
            blocks = recover(L.full,cap)
            assert blocks and len(blocks)<=cap
            cells = tuple(sum(c for i,c in enumerate(leaves) if m>>i&1) for m in blocks)
            assert max(t.depth(c) for c in cells)==d
            labels = {c:j for j,cell in enumerate(cells) for c in leaves if c & cell}
            best = dict(depth=d,tree=tree,labels=labels,online_cells=cells,paths=paths)
            break
        if best is not None and not best['depth']:
            break
    return best


def brute(t,p,b,pre):
    """Independent check via every allowed labeled function on histories."""
    @cache
    def cost(S,labels):
        if len({x for i,x in enumerate(labels) if S>>i&1})<=1:
            return 0
        return 1+min((max(cost(S&w,labels),cost(S&~w,labels))
                      for w in pre if 0 < S&w < S),default=inf)
    return min(t.advised(h) for h in product(range(1<<b),repeat=t.n)
               if cost(t.full,h)<=p)


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    n=m=0
    for task in product((1,2,3),repeat=4):
        t = Transfer([task,[1,1,2,2]],(10,12))
        for pre in ((10,12),(9,3)):
            for p in (0,1,2):
                for parts in choices(t,p,pre):
                    l=Leaves(t,parts)
                    for d in range(3):
                        _audit(l,d)
                        m+=1
                for b in (0,1,2):
                    ans=optimal(t,p,b,pre)
                    assert ans['depth']==brute(t,p,b,pre)
                    for i in range(t.n):
                        node=ans['tree']
                        while isinstance(node,tuple):
                            node=node[1+(node[0]>>i&1)]
                        assert node>>i&1 and ans['online_cells'][ans['labels'][node]]>>i&1
                    n+=1
    t=Transfer([[1,2,1,2]],())
    assert optimal(t,2,2) is None and optimal(t,1,1,(10,))['depth']==0
    # The three edges of a triangle require three labels when d=0.
    t=Transfer([[1,2,3],[3,1,2],[2,3,1]],(1,2,4))
    assert optimal(t,2,1)['depth']==1 and optimal(t,2,2)['depth']==0
    print("PASS",n,"two-stage comparisons,",m,"projected determinant and coloring checks")


if __name__=='__main__':
    main()
