from fractions import Fraction as Q
def T(z):
    return 4*z**3-3*z
def F(z):
    return T(z-z*(1-z*z)/8)
assert F(Q(3,4))>=-Q(3,4)
assert F(Q(31,32))>=Q(2,3)
assert F(Q(2,3))>=-Q(31,32)
assert T(Q(15,16))<=Q(1,2) and T(Q(127,128))<=Q(15,16)
intervals=[]
for scale,beta,a,d in [(Q(4,29),Q(1,64),Q(1,8),Q(15,16)),(Q(32,253),Q(1,512),Q(1,64),Q(127,128))]:
    intervals.append((scale*(1-7*a/8+beta),scale*(d-beta)))
assert max(i[0] for i in intervals)==Q(1,8)
assert min(i[1] for i in intervals)==Q(507,4048)
assert Q(7,8)**2<=1-Q(9,64) and 1+Q(9,64)<=Q(9,8)**2
assert Q(7,10)+Q(51,1600)<Q(4,5)
assert Q(7,10)*Q(4,29)/64==Q(7,4640)
assert 25*(1-2*Q(3,48))==Q(175,8)>9*Q(5,4)==Q(45,4)
for n,needed in [(101,136),(1001,1336),(1000000,1333334)]:
    assert 2*((n+1)//2)+(n+2)//3==needed
    print(n,"reports",needed,"bits")
print("PASS branch and tolerance inequalities")
