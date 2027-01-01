"""Exclude 12 short and 8 long messages by 20 weighted triangle bounds."""
from faces85 import F, TOP, check_radii, table


def verify():
    check_radii()
    # Label 0,1: small degree <=4 or >=5. Label 2,3: large degree <=5 or >=6.
    coeff = ((0, 0), (0, 63500), (1, 66500), (1, 119350))
    fee = (72000, -22200, 46250, -16800)
    bounds = table(coeff)
    assert len(bounds) == 20 and F == 10**12
    for t, ceiling in bounds.items():
        target = 67500 + sum(fee[i] for i in t)
        assert target * 10**6 - ceiling > 100 * 10**6
    for i, d in enumerate((4, 5, 5, 6)):
        assert (fee[i] > 0) == (i % 2 == 0)
        target = 288000 if i < 2 else 649100
        assert 2 * TOP * coeff[i][1] + d * fee[i] * F <= target * F
    total = 36 * 67500 + 8 * 288000 + 12 * 649100
    assert total == 12523200 and total * 10**6 + 43 * F // 1000 < 4 * (TOP - 1)
    print('PASS 20 face types, margins > 0.0001, vertex bounds 0.288 and 0.6491')
    print('PASS 12 short, 8 long excluded: 12.5232 < 4*pi - 0.043')


if __name__ == "__main__":
    verify()
