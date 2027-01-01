"""Audit analytic constants, angular cones, continuous strength and deadlines."""
from cap import Q, T, BAD, D, margin, limits

# All times are in billionths. Last-column estimates are only proposals.
CONES=[
    (Q(1),5113985,{6:2305196,7:4206733,8:5633281}),
    (Q(9,10),5694547,{6:794536,7:2911284,8:4499423}),
    (Q(4,5),6412930,{7:1308951,8:3096876}),
    (Q(3,4),6843636,{7:348587,8:2256190}),
    (Q(7,10),7335808,{8:1295743}),
    (Q(13,20),7903693,{8:187852})]

def constants():
    r=Q('0.72')
    a=1-35*T*T
    w=Q('1.01')
    assert 1/a < Q('1.009')
    assert 24/r**3<70 and 288/r**4<1100 and 2448/r**5<13000
    assert 1100*w*w/12/a<100
    assert (13000*w**3+3*1100*w*100*T*T)/20/a<700
    assert 100*T*T+w*w/r<Q('1.5')
    m=(Q(3,8)*T+3*T*T)/r
    assert m*m+(1-Q('0.01')**2/2)**2<1
    assert Q('0.74586482691822')+Q('0.059')/512<D
    assert Q('0.866')**2<Q(3,4)
    assert -Q('0.866')+Q('0.019')+Q('1.5')*T/8<-Q('0.8')
    assert Q('0.79')+w*T/8+Q('0.025')*(T/8)**2<Q('0.8')
    assert (Q('0.99')-T/160)**2-Q('0.8')/20>Q('0.90')
    print("PASS uniform derivative, projection and polynomial curvature constants")

def run():
    constants()
    for c,k,table in CONES:
        lo,hi=Q(k-6,10**6),Q(k+6,10**6)
        assert margin(BAD,lo,0,c)[1]<0<margin(BAD,hi,0,c)[0]
        assert int(lo)==int(hi)==min(table)-1
        print("axis support",c,"initial continuous grade between",lo,hi)
        for j,m in table.items():
            assert margin(BAD,j,Q(m-9,10**9),c)[0]>0>margin(BAD,j,Q(m+9,10**9),c)[1]
            print("  grade",j,"deadline between",m-9,m+9,"/ 1000000000")
    assert margin(BAD,8,0,Q(16,25))[1]<0
    print('PASS all stated strict signs, including failure at cosine 0.64')
if __name__=='__main__':run()
