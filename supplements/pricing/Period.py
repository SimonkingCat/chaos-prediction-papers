"""R91. Exact five-label periodic price. Four-row recurrence."""
from fractions import Fraction as Q
from itertools import product


def profiles(menu,upper):
    # a,b,c,d, B reads above five. The letters are physical tags.
    for a,b,c,d in product(range(3 if upper else 5),repeat=4):
        if a in (c,d):
            continue
        if b in (c,d):
            yield a,b,c,d,1
        elif c==d and b!=a:
            yield a,b,c,d,0
        elif (menu=='single' or c==d) and (not upper or a==b):
            yield a,b,c,d,2


def insert(front,v):
    for x in front:
        if x[0]<=v[0] and x[1]<=v[1] and x[2]<=v[2] and x[3]<=v[3]:
            return
    front[:] = [x for x in front if x[0]<v[0] or x[1]<v[1] or x[2]<v[2] or x[3]<v[3]]
    front.append(v)


def direct(w,menu,p,upper=False,double=False,bound=Q(7)):
    # Total excess in units of 1/(2*p*q). Double winds C through two laps.
    n,q = w.numerator,w.denominator
    rows = [u for u in profiles(menu,upper) if not double or (u[2]!=u[3] and u[1] in u[2:4])]
    even = p%2==0
    best = int((bound-6)*2*p*q)
    if double and p*q+2*n>=best:
        return bound
    edges = {u:[] for u in rows}
    for u in rows:
        a,b,c,d,r = u
        for v in rows:
            i,j,k,l,_ = v
            x,y = n*(a!=j),r*q+n*(b!=i)
            x,y = (2*x,2*y) if even else (x+y,0)
            dc = 2*n*(d!=l)
            if double:
                edges[u].append((v,x,y,q+n*((c!=k)+(d!=l)),dc,0))
                edges[u].append((v,x,y,q+n*((c!=l)+(d!=k)),dc,1))
            else:
                edges[u].append((v,x,y,2*(q*(c==d)+n*(c!=k)),dc,0))
    for root in rows:
        if (root[0],root[2],root[3]) != (0,1,2) or root[1]>3:
            continue
        prev = {(root,0):[(0,0,0,0)]}
        for t in range(p):
            out = {}
            for (u,parity),group in prev.items():
                for v,x,y,h,j,flip in edges[u]:
                    f = parity^flip
                    if t==p-1 and (v!=root or f!=double):
                        continue
                    if even and t%2:
                        x,y = y,x
                    key = (v,f)
                    dest = out.get(key)
                    for i0,i1,i2,i3 in group:
                        if i0+x>=best or i1+y>=best or i2+h>=best or i3+j>=best:
                            continue
                        if dest is None:
                            dest = out[key] = []
                        insert(dest,(i0+x,i1+y,i2+h,i3+j))
            prev = out
        for v in prev.get((root,int(double)),[]):
            best = min(best,max(v))
    return 6+Q(best,2*p*q)


def optimum(w,menu,p):
    if 2*w>=p:
        return Q(7)
    best = direct(w,menu,p,True)
    best = direct(w,menu,p,bound=best)
    return direct(w,menu,p,double=True,bound=best)


if __name__=='__main__':
    for p in range(1,5):
        for m in ('single','joint'):
            for w in (Q(0),Q(1,2),Q(1)):
                value = optimum(w,m,p)
                print('K5',m,'period',p,'write',w,value)
                assert value >= 6+Q(1,3)
                if p<=2:
                    assert value==(min(7,Q(13,2)+w) if p==1 else min(7,max(Q(13,2),6+w)))
    print('PASS periodic five-label recurrence')
