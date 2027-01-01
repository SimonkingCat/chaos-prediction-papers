"""Reproduce the exact single-edge rank proof by two algorithms."""
import sympy as sp
from leading import rows
from one_distance import jacobian, certificate

EXPECTED = {
    2: sp.Rational(3600909033089933387306583,6400000000000000000000000000000),
    3: -sp.Rational(435042779555081884605470450666525306608569,
                    256901120000000000000000000000000000000000000000000000)
}

def run():
    for d in (2,3):
        direct, external = rows(d)
        assert direct == jacobian(d,(1,0,0),first_order=True)
        assert external == jacobian(d,(0,0,1),first_order=True)
        assert direct.rank() == direct[:3,:].rank() == 3
        assert external.det() == EXPECTED[d]
        assert sp.Rational(certificate(d)['leading_constant']) == EXPECTED[d]
        # A nonzero residue of a rational determinant also proves nonvanishing.
        z=EXPECTED[d]
        assert z.q % 101
        residue=(int(z.p)*pow(int(z.q),-1,101)) % 101
        assert residue
        print('PASS dimension',d,'determinant',z,'residue mod 101',residue)

if __name__=='__main__':
    assert __debug__
    run()
