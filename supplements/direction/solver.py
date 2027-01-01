"""Finite correlated scenario certificates. Packet uses raw axes, delta and nu."""
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
if __package__:
    from .cap import BAD,CENTER,D,T,X,V,UNIT,dot,root,limits
else:
    from cap import BAD,CENTER,D,T,X,V,UNIT,dot,root,limits

def linear(mat):
    n=len(mat)
    for col in range(n):
        i=next((i for i in range(col,n) if mat[i][col]),None)
        if i is None:return None
        mat[i],mat[col]=mat[col],mat[i]
        mat[col]=[x/mat[col][col] for x in mat[col]]
        for i in range(n):
            if i!=col:
                mat[i]=[x-mat[i][col]*y for x,y in zip(mat[i],mat[col])]
    return [r[-1] for r in mat]

def projection(points):
    """Return support IDs, barycentric weights and projection; no floating decision."""
    if not points:raise ValueError("Empty point set")
    for size in range(1,min(4,len(points))+1):
        for ids in combinations(range(len(points)),size):
            A=[points[i] for i in ids]
            sol=linear([[Q(dot(a,b)) for b in A]+[Q(-1),Q(0)] for a in A]
                       +[[Q(1)]*size+[Q(0),Q(1)]])
            if sol is None or min(sol[:-1])<0:continue
            z=[dot(sol[:-1],col) for col in zip(*A)]
            if all(dot(z,p)>=dot(z,z) for p in points):
                return ids,sol[:-1],z
    raise ArithmeticError("Missing projection certificate")

def packet(rows):
    def rat(a):
        if type(a) not in (int,Q,str):raise ValueError("Use integer or fraction strings")
        try:return Q(a)
        except ZeroDivisionError as exc:raise ValueError("Zero denominator") from exc
    out=[]
    for row in rows:
        if len(row)!=5:raise ValueError("Expected ax,ay,az,delta,nu")
        a,b,c,d,h=map(rat,row)
        s=max(abs(a),abs(b),abs(c))
        if not s or abs(d)>X or abs(h)>V:raise ValueError("Invalid axis or deviation outside R82")
        out.append(((a/s,b/s,c/s),(d,h)))
    if not out:raise ValueError("Provide at least one scenario")
    return out

def assess(group,j,t):
    """Round thresholds up for acceptance, down for rejection."""
    hard,easy=[],[]
    for i,(a,p) in enumerate(group):
        try:pair=limits(p,j,t)
        except ArithmeticError:return dict(status='unresolved')
        if pair is None:
            return dict(status='infeasible',reason='axial',active=[i+1])
        l,h=pair
        length=root(dot(a,a))
        hard.append([x/(h*(length+Q(1,UNIT))) for x in a])
        easy.append([x/(l*length) for x in a])
    for points,safe in [(hard,True),(easy,False)]:
        labels,w,z=projection(points)
        m=dot(z,z)
        if (m>=1)!=safe:continue
        result=dict(status='certified' if safe else 'infeasible',
                    reason='inner' if safe else 'outer',
                    active=[i+1 for i in labels],projection_squared=str(m),
                    weights=list(map(str,w)))
        if safe:
            result.update(normalize_this_vector=list(map(str,z)),
                          unit_display=[float(x)/sqrt(float(m)) for x in z])
        return result
    return dict(status='unresolved')

def deadline(group,j,depth=19):
    """Use strict success/failure certificates, leave a bracket on uncertainty."""
    initial=assess(group,j,0)
    if initial['status']!='certified':
        return dict(status=initial['status'])
    a,b=Q(0),T
    for i in range(depth):
        m=(a+b)/2
        mid=assess(group,j,m)
        if mid['status']=='certified':a,initial=m,mid
        elif mid['status']=='infeasible':b=m
        else:break
    return dict(status='bracket',safe=str(a),unsafe=str(b),safe_direction=initial)


def solve(rows,budget=8,wait=0,window=False):
    if type(budget)!=int or budget<0:raise ValueError("Expected nonnegative integer budget")
    if type(wait) not in (int,str,Q):raise ValueError("Use a rational time")
    try:t=Q(wait)
    except ZeroDivisionError as exc:raise ValueError("Zero denominator") from exc
    if not 0<=t<=T:raise ValueError("Expected wait in [0,1/64]")
    group=packet(rows)
    checks=[]
    for j in range(1,9):
        out=assess(group,j,t)
        checks.append(dict(grade=j,**out))
        if out['status']=='certified':break
    lo=next((r['grade'] for r in checks if r['status']!='infeasible'),None)
    hi=next((r['grade'] for r in checks if r['status']=='certified'),None)
    feasible=False if lo is None or lo>budget else (True if hi and hi<=budget else None)
    result=dict(round=83,wait=str(t),budget=budget,min_cost=hi if lo==hi else None,
                cost_status='infeasible' if lo is None else 'exact' if lo==hi else 'unresolved',
                within_budget=feasible,first_certified_grade=hi,checks=checks)
    if window:
        result['deadline']=deadline(group,min(budget,8))
    return result

def test():
    def record(a,p):return (*a,*p)
    A,B,C=(1,0,0),(0,1,0),(0,0,1)
    good=(X,V)
    tetra=[record(n,good) for n in ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))]
    for omit in range(4):
        assert assess(packet(tetra[:omit]+tetra[omit+1:]),8,0)['status']=='certified'
    r=assess(packet(tetra),8,0)
    assert r['status']=='infeasible' and len(r['active'])==4
    print('PASS four-way failure, every triple succeeds')
    octant=[record(A,BAD),record(B,CENTER),record(C,(4*X/5,4*V/5))]
    table=[(octant,6),(octant[:2],6),([record(A,BAD),record(B,BAD)],8),
           ([record(a,BAD) for a in (A,B,C)],None),
           (octant+[record(A,BAD)],6),([record(A,BAD)],6)]
    for rows,price in table:
        out=solve(rows)
        assert out['min_cost']==price and out['within_budget']==(price is not None)
        print('PASS correlated input length',len(rows),'minimum',price)
    assert solve(octant,5)['within_budget'] is False
    assert solve(octant,8,'1/128')['within_budget'] is False
    for row in ([],[(0,0,0,0,0)],[(0,0,1,1,1)],[(1,0,0,0,0.0)]):
        try:solve(row)
        except ValueError:continue
        raise AssertionError("bad input accepted")
    print('PASS budgets, delay, malformed data')
if __name__=='__main__':test()
