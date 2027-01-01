"""Exact integer-price gaps for readings with adversarial interval noise."""
from verify import X,V,EX,EV,DT,T,S,E,D,BAD,BASE,GOOD,distance,fee,Q

def run():
    delta_step=Q(99,100)*DT/64
    excess=Q(9,1000)
    print("mode | common-reading witness (low, other) prices | regret | safe prefix radius bound")
    for tag,x,v,r in [('none',X,V,5),('X',EX,V,2),('V',X,EV,4),('XV',EX,EV,1)]:
        other=(-X+2*x,-V+2*v)
        assert fee(BAD)==6 and fee(other)==6-r
        assert (1+excess)*2*(x+DT*v) <= delta_step*r
        print(tag, (6,6-r),r, (1+excess)*(x+DT*v))
        if tag!='XV':
            # the reported prefix contains the endpoint T
            assert distance(*other)-distance(*BAD)-2*E > S//5000
        else:
            assert (1+excess)*(x+DT*v)<Q(1,10000)
    assert (1+excess)*(EX+DT*V)<Q(1,2000)
    assert (1+excess)*(X+DT*EV)<Q(1,2000)
    # Combined measurement of delta+T*nu. It can also be formed from XV.
    eh=EX+DT*EV
    joint=eh+excess*(X+DT*V)
    assert joint<Q(1,10000) and 2*joint<delta_step
    assert fee((-X+2*EX,-V))==5
    assert 2*DT*V>Q(1,5000)
    print("H", (6,5),1,'terminal radius <=',joint)
    # Feasible cost labels and minimum ideal codebook, checked by a second covering count.
    assert {fee(p) for p in [BAD,GOOD,BASE,(-X,V),(X,-V),(-X,-EV)]}==set(range(1,7))
    for r in range(6):
        sets=[{j for j in range(1,7) if j<=a<=j+r} for a in range(1,9)]
        n=min(s.bit_count() for s in range(1,256)
              if len(set().union(*(p for i,p in enumerate(sets) if (s>>i)&1)))==6)
        assert n==(6+r)//(1+r)
        print('max overpayment',r,': ideal labels',n,'fixed bits',(n-1).bit_length())
    # With zero-valued readings in both channels, 3 is safe and 2 fails.
    assert fee((-EX,-EV))==fee((EX,EV))==3
    print("PASS zero readings XV identify the cheapest action throughout their cell")

def calibration():
    # Uniformly scale both error radii. Find the largest feasible scale.
    g=10**6
    for t,j in ((0,3),(0,4),(0,5),(T//2,6),(T//2,7),(T//2,8)):
        def f(i):
            return distance(-X*i/g,-V*i/g,j,t)-D
        a,b=0,g
        assert f(a)>E and f(b)<-E
        while b-a>1:
            m=(a+b)//2
            if f(m)>E:a=m
            elif f(m)<-E:b=m
            else:
                a,b=m-1,m+1
                break
        assert f(a)>E and f(b)<-E and b-a<=2
        print('delay',t,'budget',j,'critical scale in',a,b,'/ 1000000')

if __name__=='__main__':
    run()
    calibration()
