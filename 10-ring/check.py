"""Integer tests for the horizon and joint coding formulas."""
from itertools import product


def step(s):
    return ''.join("0000122"[int(a)+int(b)+int(c)] for a, b, c in
                   zip(s[-1:]+s[:-1], s, s[1:]+s[:1]))


def mass(s):
    return sum(map(int, s))


def forecast(x):
    n = len(x)
    for t in range(1, n+2):
        x = step(x)
        yield mass(x)


def local():
    for n in range(3, 9):
        for word in product("012", repeat=n):
            s = ''.join(word)
            low = any(v in s+s for v in ("0", "111", "1121", "1211"))
            values = list(forecast(s))
            if low:
                assert all(v <= 2*max(n-i, 0) for i, v in enumerate(values, 1))
            else:
                assert min(values)*2 >= 3*n and values == sorted(values)
            assert values[-2] == values[-1]
    for n in range(5, 51):
        data = list(forecast('0'+'2'*(n-1)))
        assert data[1:n-2] == [2*(n-t) for t in range(2, n-1)]
        assert data[n-2] > 0 and data[n-1] == 0
    for length in range(4, 36):
        for odd in (0, 1):
            x = '00'+'1'*odd+'2'*length+'00'
            for t in range(length-1):
                assert mass(x) == 2*(length-t)+odd
                x = step(x)


def count(m, h, t):
    return m+1+min(3*m-1, 2*max(2*m*h-t, 0)//(h+1))


def parameters(m, h):
    n = 2*m*h
    assert h % 2 == 0 and h >= 8*m+8
    assert 2*n+1 <= 4*m*(h+1)
    assert 2*n-(m-1)*(h+2)-(3*m-1)*(h+1)-4 > h
    assert 3+(h+2)*(4*m-1)//2 <= n-2
    assert 2*(h+2)*(m-1)+3 <= n
    for j in range(1, 3*m):
        t = n-(j*(h+1)+1)//2
        assert count(m, h, t) == m+1+j
        assert count(m, h, t+1) == m+j


def joint(m, h):
    n, d = 2*m*h, h+2
    for i in range(4*m):
        r = 3+i*d//2
        data = list(forecast('0'*r+'2'*(n-r)))
        assert (2*n-data[n-1], 2*n-data[0]) == (2*n, 8+i*d)
    for i in range(m):
        for j in range(i, m):
            x = '1122'*(d*i//2)+'12'*(d*(j-i)+1)+'2'
            assert len(x) <= n
            data = list(forecast(x.ljust(n, '2')))
            assert (2*n-data[n-1], 2*n-data[0]) == (d*i, d*j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    local()
    for m in range(1, 101):
        h = 8*m+8
        parameters(m, h)
        if m <= 4:
            joint(m, h)
    parameters(25, 2_000_000)
    for t, expected in [(1, 100), (25999963, 100), (25999964, 99),
                        (60999980, 65), (60999981, 64), (92999996, 33),
                        (92999997, 32), (100000000, 26)]:
        assert count(25, 2_000_000, t) == expected
    print("PASS local and segment checks, 100 precision families, joint witnesses")
    print("N=100000000: first 100, terminal 26, joint", 100+25*26//2)
