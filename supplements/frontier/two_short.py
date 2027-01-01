"""A feasible 2 + 28 mixed prefix witness for grade 8 and latency .000950181.
Use 0000 and 0001 as short labels, then five-bit labels 00100 through 11111.
At the encoder maximize the projection divided by the certified threshold
using the listed inward vectors. At the decoder normalize the chosen vector.
"""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "direction"))
try:
    from cap import BAD, margin, Q
    from bits import dot, cross, sub
finally:
    sys.path.pop(0)

if not __debug__:
    raise RuntimeError("Run without -O")
S=10**7
E=Q(".000950181")
B=(8472661,9205966)
BOOK=[
    (-3547144, -8668585, -3503339),
    (5324967, -5004281, 6826557),
    (-9612297, 118365, 2754946),
    (628760, 1433346, 9876749),
    (-2118132, -4414018, 8719515),
    (-5741821, 7419338, -3461920),
    (8334242, -5336521, -1435948),
    (-6866914, -5948392, 4178769),
    (-2268788, 9646618, 1339906),
    (-6283995, -2302253, -7430412),
    (3946244, -9178360, 429939),
    (-8937890, 2638792, -3626414),
    (9524967, -586476, 2988483),
    (-3374842, 5961062, 7285339),
    (-3787867, 3142436, -8705007),
    (2256031, 2643481, -9376690),
    (-8908344, -4155843, -1835852),
    (2397988, 7546833, 6106959),
    (-375236, -3383143, -9402847),
    (9443450, 1180199, -3070564),
    (6206460, 2898553, 7285480),
    (7806223, 6064623, 1511032),
    (6290869, 5365952, -5624190),
    (3630590, -7217976, -5892336),
    (-55267, 8227215, -5684176),
    (6398494, -1867499, -7454643),
    (-7720439, 5628571, 2951949),
    (-1578679, -9030087, 3995659),
    (-6183972, 217652, 7855642),
    (3564856, 9323243, -607397),
]

def verify():
    assert len(BOOK)==30 and all(0<dot(p,p)<=S**2 for p in BOOK)
    for j,b in enumerate(B,4):
        assert margin(BAD,8,j*E,Q(b,S))[0]>0
    R=B[0]*B[1]
    vs=[tuple(x*B[int(i<2)] for x in v) for i,v in enumerate(BOOK)]
    count=0
    for p,q,r in combinations(vs,3):
        a=cross(sub(q,p),sub(r,p))
        off=dot(a,p)
        side=[dot(a,v)-off for v in vs]
        if max(side)>0 and min(side)<0:
            continue
        assert (max(side)==0 and min(side)<0 and off>0) or (max(side)>0 and min(side)==0 and off<0)
        assert off**2>R**2*dot(a,a)
        count+=1
    assert count==56
    print("PASS latency .000950181, two short and 28 long, 56 facets")

if __name__=="__main__":
    verify()
