"""Validate exact upward rounding of the 145 imported polygon bounds."""
import sys
from fractions import Fraction as Q
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[0] / "frontier"))
try:
    from area84 import tables, regular, PI
finally:
    sys.path.pop(0)


def main():
    tab, _ = tables(Q('0.00095496179'))
    assert 400000*PI.lo > 1256637
    rows = [[0,0,0] + [-((-100000*tab[d,k][1])//1) for k in range(3,32)]
            for d in range(1,6)]
    text = (ROOT/"Prefix85.lean").read_text(encoding="utf-8")
    found = re.findall(r'^  \| ([1-5]) => \[([0-9, ]+)\]$', text, re.M)
    assert [int(i) for i, _ in found] == list(range(1,6))
    assert [list(map(int, row.split(","))) for _, row in found] == rows
    # The short threshold is slightly below the original interval endpoint.
    # Recheck both radii before discarding redundant directions in relaxed hulls.
    for d, c in ((4, Q("0.8486276")), (5, Q("0.92260219454"))):
        for k in range(3, 32):
            assert 100000*regular(k, c).hi <= rows[d-1][k]
    print("PASS length 6 impossible at ell = 0.00095496179")
    print("PASS 4*pi*100000 > 1256637 and 5 x 29 integer bounds in Prefix85.lean")
    print("PASS all 58 relaxed polygon bounds at 0.8486276 and 0.92260219454")


if __name__ == "__main__":
    main()
