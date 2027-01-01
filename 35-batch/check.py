"""Full integer replay. Python 3.10+, C++17 compiler, assertions required."""
from base64 import b64decode
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from lzma import decompress
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TARGET = (2**39+99)//100


def histories(n=20, gap=0, weight=1):
    if not n:
        yield gap, weight
    elif gap:
        yield from histories(n-1, 0, weight)
        yield from histories(n-1, 1, weight)
    elif n == 1:
        yield 1, weight
        yield 2, weight
    else:
        yield from histories(n-2, 0, weight)
        yield from histories(n-2, 0, weight)
        yield from histories(n-2, 1, 2*weight)


def network():
    edges = [(int(i), int(j)) for i, j in
             re.findall(r"compare\((\d),(\d)\)", (HERE/"frontier.cpp").read_text())]
    assert len(edges) == 19
    for bits in product(range(2), repeat=8):
        v = list(bits)
        for a, b in edges:
            v[a], v[b] = max(v[a], v[b]), min(v[a], v[b])
        assert v == sorted(bits, reverse=True)


def run(folder, name, *args, data=None):
    file = folder/name
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native",
                    str(HERE/(name+".cpp")), "-o", str(file)], check=True)
    return subprocess.check_output([file, *args], cwd=HERE, input=data, text=True)


def upper(folder):
    text = run(folder, "frontier")
    lines = iter(text.splitlines())
    for count in (13, 56, 111, 173):
        assert int(next(lines)) == count
        for _ in range(count):
            assert len(next(lines).split()) == 40
    assert next(lines, None) is None
    frontier = folder/"all.txt"
    frontier.write_text(text)
    data = decompress(b64decode((HERE/"prices.b64").read_bytes()))
    fees = struct.unpack("<127469H", data)
    result = run(folder, "price", str(frontier), data=" ".join(map(str, fees))+"\n")
    assert tuple(map(int, result.split())) == (0, 131072, 131072, 131072, 39107920576, 7649240)
    return fees


def verify():
    network()
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=3) as pool:
        folder = Path(tmp)
        price = pool.submit(upper, folder)
        construct = pool.submit(run, folder, "construct")
        scores = pool.submit(run, folder, "capacity", "--fixed")
        money = [tuple(map(int, s.split())) for s in scores.result().splitlines()]
        assert [r[0] for r in money] == list(range(8841))
        fees = price.result()
        hist = list(histories())
        assert len(hist) == len(fees) and sum(w for g, w in hist) == 2**20
        assert sum(8*w*p for p, (g, w) in zip(fees, hist)) == 39107920576
        base = sum(w*money[p][1+g] for p, (g, w) in zip(fees, hist))
        excess = 7649240
        upper11 = (base+2048*excess)//10
        needed = (10*TARGET-base+excess-1)//excess
        assert (base, upper11, needed) == (38768617718, 5443426123, 2119)
        result = construct.result()
        assert "decay 5499771874" in result and "survive 9583291364" in result
        print(result.strip())
        print("11-bit upper", upper11, "target", TARGET, "necessary rows", needed)
        print("PASS fixed batch, minimum 12 bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
