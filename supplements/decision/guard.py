"""Paper 45, fixed permanently installed sensors, read freely every tick."""
from snapshot import A,TH,sites
from functools import cache
from fractions import Fraction as Q
from collections import Counter
FULL=127
def free(x):
    return sum((sum(v for i,v in enumerate(row) if x>>i&1)>=t)<<j
               for j,(row,t) in enumerate(zip(A,TH)))
fee=[sum(c for i,c in enumerate((3,4,4,4,4,4,1)) if a>>i&1) for a in range(128)]
missing=[127^free(127^b) for b in (1,2,4,8,16,32,64)]
def check_physical():
    assert free(127)==127
    for j,x in enumerate([127^(1<<j) for j in range(7)]+[127]):
        for a in range(128):
            nxt={(free(x)&~s)|a for s in (0,1,2,4,8,16,32,64)}
            safe=all(y.bit_count()>=6 for y in nxt)
            assert safe==((127^free(x))&~a==0 or a.bit_count()>=6)
            if safe and a.bit_count()<6:
                assert nxt=={127}|{127^(1<<i) for i in range(7) if not a>>i&1}
            if safe and a.bit_count()>=6:
                assert nxt-{127}=={127^(1<<i) for i in range(7) if not a>>i&1}
@cache
def parts(p,S):
    out=[0]
    for j in range(7):
        if p>>j&1:continue
        if S>>j&1:out.append(missing[j])
        else:out[0]|=missing[j]
    return tuple(set(out))
@cache
def legal(req,k):
    return tuple(a for a in range(128) if a.bit_count()<=k and
                 (req&~a==0 or a.bit_count()>=6))
def op(k,S,h):
    @cache
    def val(req):
        return min((fee[a]+h[a] for a in legal(req,k) if a in h),default=None)
    ret={}
    for p in h:
        prices=list(map(val,parts(p,S)))
        if None not in prices:ret[p]=max(prices)
    return ret
def kernel(k,S):
    v={a:0 for a in range(128) if a.bit_count()<=k or a==127}
    for i in range(1,len(v)+2):
        b=op(k,S,v)
        if 127 not in b:return {},i
        if b.keys()==v.keys():return v,None
        v=dict.fromkeys(b,0)
    raise AssertionError
def solve(k,S):
    h,dead=kernel(k,S)
    if dead:return ('F',dead)
    z=h.copy()
    # Find the additive eigenvalue, then certify both inequalities exactly.
    hist=[h]
    for i in range(1,240):
        z=op(k,S,z)

        if i>12:
            for j in range(1,min(i,12)+1):
                d={z[p]-hist[-j][p] for p in z}
                if len(d)==1:
                    rate=Q(d.pop(),j)
                    return certify(k,S,rate,h)
        hist.append(z)
    # Several components can have different slopes. Certify an upper
    # domain containing FULL and use the entire kernel for the lower bound.
    r=Q(z[FULL]-hist[-13][FULL],12)
    subset={x:0 for x in h if z[x]-hist[-13][x]==12*r}
    return certify(k,S,r,subset)
def certify(k,S,r,h):
    z,_=kernel(k,S)
    for _ in range(200):
        b=op(k,S,h)
        h2={x:max(0,b[x]-r) for x in h}
        if h2==h:break
        h=h2
    for _ in range(200):
        y=op(k,S,z)
        z2={x:min(z[x],y[x]-r) for x in z}
        if z2==z:break
        z=z2
    assert FULL in h and h[FULL]==0 and set(h)==set(op(k,S,h))
    assert all(h[x]>=0 and b<=h[x]+r for x,b in op(k,S,h).items())
    lower=op(k,S,z)
    assert lower.keys()==z.keys() and all(lower[x]>=z[x]+r for x in z)
    return r,h[127]
if __name__=='__main__':
    check_physical()
    print('required protection after each missing site:',list(map(sites,missing)))
    for k in range(1,8):
        out=[solve(k,S) for S in range(128)]
        print(k,Counter(out))
        for r in (8,9,10,11):
            good=[i for i,o in enumerate(out) if isinstance(o[0],Q) and o[0]<=r]
            if good:
                minsets=[x for x in good if not any(y!=x and x&y==y for y in good)]
                print(k,r,list(map(sites,minsets)))
