from fractions import Fraction as Q
assert __debug__
c=Q(3,4)
assert Q(1,2)-(c-c**8)/8==Q(219553,524288)
assert 4*Q(17,20)*Q(3,20)>Q(1,2)
for a in [Q(7,16),Q(31,64),Q(63,128)]:
    t=min(Q(1,2),4-8*a)
    assert Q(1,8)+a<=Q(5,8)-t/8 and t/8+a<=Q(1,2)
x,y=1,2
for n in range(1,17):
    words=[k for k in range(1<<n) if k & (k<<1)==0]
    assert len(words)==y
    assert all((k>>1) & ((k>>1)<<1)==0 for k in words)
    if n<=9:
        assert all(v & ~w for v in words for w in words if v>w)
    x,y=y,x+y
print("PASS golden words up to 16, critical order through 9, rational bounds")
