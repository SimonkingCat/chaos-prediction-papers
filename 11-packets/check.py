"""Partial Moore machines for rule 1665. No third-party packages.

Each row is (output, next on 0, next on 1, next on 2). -1 is undefined.
Mapping from the extension state (q,x) is read at position 3*q+x.
"""
F = (0, 0, 2, 1, 2, 0, 2)
SEED = [(2, 0, 0, 0)]


def require(ok):
    if not ok:
        raise ArithmeticError("failed certificate")


def machine_product(machine):
    g = []
    for row in machine:
        a = row[0]
        for x, u in enumerate(row[1:]):
            g.append(tuple(3*u + F[a+x+c] if u >= 0 else -1 for c in range(3)))
    return g


def ranks(g):
    """Two DFS passes, followed by a direct order check on every edge."""
    n = len(g)
    back = [[] for _ in g]
    for v, edges in enumerate(g):
        for w in edges:
            if w >= 0:
                back[w].append(v)
    seen = bytearray(n)
    order = []
    for root in range(n):
        if seen[root]:
            continue
        todo = [root]
        while todo:
            v = todo.pop()
            if v < 0:
                order.append(~v)
            elif not seen[v]:
                seen[v] = 1
                todo.append(~v)
                todo.extend(w for w in g[v] if w >= 0)
    c = [-1]*n
    k = 0
    for root in reversed(order):
        if c[root] >= 0:
            continue
        todo = [root]
        while todo:
            v = todo.pop()
            if c[v] < 0:
                c[v] = k
                todo.extend(back[v])
        k += 1
    require(min(c) >= 0)
    for v, edges in enumerate(g):
        for w in edges:
            if w >= 0:
                require(c[v] <= c[w])
    return c


def step(machine):
    """Append one arbitrary interior site and cover all time-closed paths."""
    g = machine_product(machine)
    rank = ranks(g)
    sub = [tuple(w if w >= 0 and rank[w] == rank[v] else -1 for w in edges)
           for v, edges in enumerate(g)]
    live = [v for v, edges in enumerate(sub) if max(edges) >= 0]
    # For an actual SCC, both ends of every retained edge have outgoing edges.
    c = [v % 3 if max(edges) >= 0 else -1 for v, edges in enumerate(sub)]
    c.append(-1)   # c[-1] for a missing edge
    while True:
        keys = [(c[v], c[sub[v][0]], c[sub[v][1]], c[sub[v][2]]) for v in live]
        classes = {key: i for i, key in enumerate(sorted(set(keys)))}
        d = [-1]*len(c)
        for v, key in zip(live, keys):
            d[v] = classes[key]
        if c == d:
            break
        c = d
    out = [None]*len(classes)
    for v in live:
        row = (v % 3, *(c[w] for w in sub[v]))
        require(out[c[v]] in (None, row))
        out[c[v]] = row
    mapping = c[:-1]
    check_step(machine, out, mapping, rank)
    return out, mapping, rank


def check_step(machine, out, mapping, rank):
    """Verify the periodic cover using only local equalities and inequalities."""
    require(len(mapping) == len(rank) == 3*len(machine))
    require(all(row and len(row) == 4 and 0 <= row[0] < 3 and
                all(-1 <= w < len(out) for w in row[1:]) for row in out))
    for q, row in enumerate(machine):
        for x in range(3):
            target = row[1+x]
            if target < 0:
                continue
            v = 3*q+x
            for c in range(3):
                w = 3*target + F[row[0]+x+c]
                require(rank[v] <= rank[w])
                if rank[v] == rank[w]:
                    i, j = mapping[v], mapping[w]
                    require(0 <= i < len(out) and 0 <= j < len(out))
                    require(out[i][0] == x and out[i][c+1] == j)



def height(m,b):
    # Exactly h applications suffice when every surviving state is a self-loop.
    states = set(range(len(m)))
    h = 0
    while not all(m[v][b+1] == v for v in states):
        states = {m[v][b+1] for v in states if m[v][b+1] >= 0}
        h += 1
        require(h <= len(m))
    return h,len(states)

def machines():
    m = SEED
    print("width states on_0_delay on_0_loops on_2_delay on_2_loops equal_to_previous")
    delay = 0
    for k in range(1,27):
        n, mapping, _ = step(m)
        t0,u0 = height(n,0)
        t2,u2 = height(n,2)
        delay = max(delay,t0,t2)
        print(k,len(n),t0,u0,t2,u2,int(m==n),flush=True)
        if k==26:
            require(m==n and len(n)==5759)
        m = n
    print("one-sided delay at most",delay)
    return m,mapping


"""Uniform checks for shortening a zero run at a 2, with an arbitrary left side."""
from itertools import product

DIGITS = '0021202'
RULE = {''.join(x): DIGITS[sum(map(int, x))] for x in product('012', repeat=3)}


def check_collision(condition):
    if not condition:
        raise RuntimeError('collision certificate failed')


def inside(word):
    return ''.join(RULE[word[i:i+3]] for i in range(len(word)-2))


def tail(word):
    # Input and output begin at sites -5 and -4, respectively.
    # The rightmost possible changed site is one past the input.
    return inside(word + '2222').rstrip('2')


def short():
    # Compare gaps 6 and 7 on sites >= -5. To the left they coincide.
    a = '2' + '0'*6 + '1'
    b = '2' + '0'*7 + '1'
    pairs = {(''.join(p)+a, ''.join(p)+b) for p in product('012', repeat=5)}
    counts = [len(pairs)]
    for _ in range(18):
        after = set()
        for x, y in pairs:
            check_collision((x+'22')[:2] == (y+'22')[:2])
            u, v = tail(x), tail(y)
            if u != v:
                for c in '012':
                    after.add((c+u, c+v))
        pairs = after
        counts.append(len(pairs))
    check_collision(not pairs)
    print('6 vs 7 | unmatched pairs', *counts)


def front():
    # Read backwards from coordinate t. Append a free symbol until full.
    heads = {'2'}
    counts = [1]
    for t in range(24):
        heads = {inside('00'+w) + c for w in heads
                 for c in ('012' if t < 12 else ('',))}
        counts.append(len(heads))
    check_collision(len(heads) == 13 and {inside('00'+w) for w in heads} == heads)
    check_collision(all(len(w) == 13 and w.endswith('22') for w in heads))
    print('prefix counts', *counts)
    for w in sorted(heads):
        # Index eight of the array is site r-12, where r = 2g-4.
        # Include eight blank cells on each side. Re-pad before each step.
        row = '2'*8 + w[::-1] + '001' + '2'*8
        first = []
        for j in range(8):
            if row.strip('2'):
                offset = len(row)-len(row.lstrip('2'))-20
                check_collision(offset >= j-10)
                first.append(offset)
            row = inside('2'+row+'2')
        check_collision(not row.strip('2'))
        print(w, '| first offsets', *first, '| gone by', len(first))



# All components of the certificate are local to this file.
# Inlined cursor computation, compiled into a temporary directory.
CURSOR = r"""// Cursor at the low trit of a reversed 15-cell word.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int pow3(int k) { return k ? 3 * pow3(k-1) : 1; }
constexpr int W = 15, G = 6, N = pow3(W);
constexpr int F[] = {0,0,2,1,2,0,2};
using Table = std::vector<std::uint8_t>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid potential");
}

// A negative entry encodes the common W-1 low trits of three backward edges.
int transition(int word) {
    if (word % 3 == 2) return -1 - word/3;
    if (word % pow3(G+2) == 1) return -1 - (word/3 + 1);
    int a = 2, b = 2, next = 0;
    for (int j = 0, base = 1; j < W; ++j, base *= 3) {
        int c = word % 3;
        word /= 3;
        next += base * F[a+b+c];
        a = b;
        b = c;
    }
    return next;
}

// Reconstruct every edge from the digits, independent of the relaxation.
void verify(const Table& h) {
    long long edges = 0, shrinks = 0;
    for (int x = 0; x < N; ++x) {
        std::array<int,W+2> d{};
        d[0] = d[1] = 2;
        int v = x;
        for (int j = 2; j < W+2; ++j, v /= 3) d[j] = v % 3;
        bool shrink = d[2] == 1;
        for (int k = 3; k <= G+3; ++k) shrink &= d[k] == 0;
        if (d[2] == 2 || shrink) {
            shrinks += shrink;
            if (shrink) d[3] = 1;
            for (int a = 0; a <= 2; ++a) {
                int y = a;
                for (int j = W+1; j >= 3; --j) y = 3*y + d[j];
                require(h[x] >= h[y] - 1);
                ++edges;
            }
        } else {
            int y = 0;
            for (int j = W-1; j >= 0; --j)
                y = 3*y + F[d[j]+d[j+1]+d[j+2]];
            require(h[x] >= 1 + h[y]);
            ++edges;
        }
    }
    std::cout << "words " << N << " | shrink words " << shrinks
              << " | verified edges " << edges << '\n';
}

int main() {
    std::vector<int> next(N);
    for (int i = 0; i < N; ++i) next[i] = transition(i);
    Table h(N), b(N);
    for (int t = 1; t <= 160; ++t) {
        bool changed = false;
        for (int i = 0; i < N; ++i) {
            int j = next[i], value;
            if (j >= 0) value = 1 + h[j];
            else {
                j = -1 - j;
                value = std::max({h[j], h[j+N/3], h[j+2*(N/3)]}) - 1;
            }
            b[i] = static_cast<std::uint8_t>(std::max(0, value));
            changed |= b[i] != h[i];
        }
        if (!changed) {
            int cap = *std::max_element(h.begin(), h.end());
            require(cap == 11);
            std::cout << "width " << W << " | gap " << G << " | passes " << t
                      << " | maximum " << cap << '\n';
            verify(h);
            std::cout << "PASS\n";
            return 0;
        }
        h.swap(b);
    }
    throw std::runtime_error("iteration did not stabilize");
}
"""

def verify_cursor():
    from pathlib import Path
    from subprocess import run
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as directory:
        src=Path(directory)/"cursor.cpp"
        exe=Path(directory)/"cursor"
        src.write_text(CURSOR, encoding="utf-8")
        run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
        run([str(exe)],check=True)

if __name__ == "__main__":
    short()
    front()
    machines()
    verify_cursor()
    print("All three finite certificates passed.")
