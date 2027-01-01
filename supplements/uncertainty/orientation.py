"""Exact arithmetic for the uniform inequalities in Orientation.md. No integration."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def check():
    T, R, rho = Q(1,64), Q(1,40), Q(72,100)
    d, u, target = Q(1,2500), Q(1,8), Q(373,500)
    l, h = Q(3,4)-d, Q(3,4)+d
    slow, fast = Q(24,100), Q(26,100)
    ylo, zlo, zhi = 1-R, Q(1224,1000), Q(1276,1000)
    va, vb = Q(1,5), Q(1,7)
    assert va**2+vb**2 < Q(1,4)**2
    assert fast**2+va**2+vb**2 < 1 and Q(1,3)**2+Q(1,6)**2 < 1
    assert (Q(1,3)+fast)**2+va**2+(Q(1,6)+vb)**2 < 1
    assert l-R > rho and (zlo+R)**2 < 1+l*l and 1+h*h < (zhi-R)**2
    assert 12/rho**2 < 24 and (1+u+24*T)*T < R
    assert Q(1,3) > 8*T/rho**2 and slow > u
    assert 2*rho**2 > R**2 and h*h+R*R < Q(751,1000)**2
    lower = 3*h/Q(751,1000)**3+3*rho/zhi**3
    upper = 3/rho**2+3*R/ylo**3+3/zlo**2
    assert lower > Q(635,100) and upper < 8
    assert 3*R/rho**3+3/ylo**2+3/zlo**2 < 6

    wrong = h-slow*T-Q(635,200)*T*T
    five = l-fast*T-Q(635,200)*T*T
    six = l-fast*T+Q(6,64)*T-4*T*T
    transverse = T/4+3*T*T
    assert wrong**2+(transverse+u*T)**2 < target**2
    assert rho > u*T and target > Q(5,64)*T
    assert five**2+transverse**2 < (target-Q(5,64)*T)**2
    assert six > target
    print('PASS axial deceleration strictly between 6.35 and 8, transverse norm < 6')
    print('PASS any nonpositive axial impulse fails, including oblique impulses')
    print('PASS all directions up to grade 5 fail at the adverse corner, axial 6 works now')
    print('Uniform lower bound on grade 6 initial-action clearance:', six-target)
    print('Signed reading requires closed noise radius strictly below', l)


if __name__ == '__main__':
    check()
