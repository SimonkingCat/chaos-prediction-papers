"""Counting short-read protocols with integer arithmetic only."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
from math import comb


def height_count(n, k, gap):
    """Best band at fixed count. A vector is indexed by two pending-zero bits."""
    s = 2*n-k
    solo = min(s, gap)
    states = {0: {(1, 0, 0, 0)}}
    for i in range(solo+(s-solo)//2):
        pair = (i >= solo)
        layers = defaultdict(set)
        for h, pool in states.items():
            for vec in pool:
                next_bands = defaultdict(lambda: [0]*4)
                for flag, ways in enumerate(vec):
                    if not ways:
                        continue
                    l, r = divmod(flag, 2)
                    y = h + ((min(i, solo)+l+r-h) % 2)
                    for a in range(2-l):
                        for b in range(2-r if pair else 1):
                            z = y+a+b
                            if z > k:
                                continue
                            dest = 2*(1-l-a) + (1-r-b if pair else 0)
                            next_bands[z][dest] += ways
                            if z:
                                next_bands[z-1][dest] += ways
                for g, counts in next_bands.items():
                    new = tuple(counts)
                    if not any(all(a >= b for a, b in zip(old, new)) for old in layers[g]):
                        layers[g] = {old for old in layers[g]
                                     if any(a > b for a, b in zip(old, new))}
                        layers[g].add(new)
        states = layers
    best = 0
    for h, pool in states.items():
        for vec in pool:
            score = 0
            for flag, ways in enumerate(vec):
                l, r = divmod(flag, 2)
                y = h+((solo+l+r-h) % 2)
                if (s-solo) % 2:
                    take = ((y == k and l+r == 1) or (y+1 == k and l+r == 0))
                else:
                    take = (y == k and l == r)
                if take:
                    score += ways
            best = max(best, score)
    return best


@lru_cache(None)
def optimum(n, gap):
    if gap > 2*n:
        return optimum(n, 2*n)
    return max(height_count(n, k, gap) for k in range(n+1))


def protocol(q):
    n = 39-q

    @lru_cache(None)
    def best(t, gap):
        if not t:
            return optimum(n, gap)
        return max(sum(best(t-1, abs(gap+sign*a)) for a in (1, 2))
                   for sign in (1, -1))

    def fixed(left):
        right = q-left
        return sum(comb(left, a)*comb(right, b)*optimum(n, abs(left+a-right-b))
                   for a in range(left+1) for b in range(right+1))

    ways = Counter({0: 1})
    for _ in range(q):
        after = Counter()
        for a, w in ways.items():
            for i in (1, 2):
                after[abs(a-i)] += w
        ways = after
    bal = sum(w*optimum(n, a) for a, w in ways.items())
    answers = [fixed(i) for i in range(q+1)]
    print("depth", q, "adaptive", best(q, 0), "fixed", max(answers),
          "splits", [i for i, v in enumerate(answers) if v == max(answers)],
          "balanced", bal, "gaps", sorted(ways.items()), flush=True)
    print("leaf scores", [optimum(n, i) for i in range(2*n+1)], flush=True)
    return best(q, 0), max(answers), bal


def test_waves():
    for m in range(8):
        for bits in product("12", repeat=m):
            k = bits.count("1")
            s = "".join("1" if b == "1" else "00" for b in bits)
            for key in ("1", "2"):
                word = "".join(b+"122" for b in bits)+key+"1122"
                mass = 8*m+(6 if key == "1" else 8)-2*k
                for t in range(1, len(word)+1):
                    word = "".join("0000122"[int(x)+int(y)+int(z)] for x, y, z in
                                   zip(word[-1:]+word[:-1], word, word[1:]+word[:1]))
                    if key == "1" and t >= 2:
                        j = t//4
                        extra = 0
                        if t % 4 <= 1 and 1 <= j <= (len(s)+1)//2:
                            extra = int(s[j-1])+int(s[-j])
                        mass = max(0, mass-2-extra)
                    assert mass == sum(map(int, word))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_waves()
    target = (2**39+99)//100
    a, b, c = protocol(22)
    assert (a, b, c) == (5135575698, 4991956702, 4945783424) and a < target
    assert max(optimum(17, g) for g in range(35)) == 1268
    a, b, c = protocol(23)
    assert (a, b, c) == (6671739578, 6534081249, 6566881978)
    assert 15*(2**19)*min(optimum(16, g) for g in range(3)) >= target
    assert (2**19)*(comb(16, 7)+comb(16, 8)) >= target
    print("PASS two-class threshold", target)

    per = comb(16, 7)+comb(16, 8)
    quota = (target+per-1)//per
    def dead_after_quota(left):
        hist = Counter()
        right = 23-left
        for a in range(left+1):
            for b in range(right+1):
                hist[optimum(16, abs(left+a-right-b))] += comb(left, a)*comb(right, b)
        left_to_spend, hits = quota, 0
        for value, count in sorted(hist.items()):
            spend = min(count, left_to_spend)
            left_to_spend -= spend
            hits += (count-spend)*value
        assert not left_to_spend
        return hits
    vals = [dead_after_quota(i) for i in range(24)]
    print("survival slots", quota, "survival hits", quota*per)
    print("constrained fixed optimum", max(vals), [i for i, v in enumerate(vals) if v == max(vals)])
    assert (quota, quota*per) == (226144, 5497560640)
    assert max(vals) == 6376226802 and [i for i, v in enumerate(vals) if v == max(vals)] == [11, 12]
