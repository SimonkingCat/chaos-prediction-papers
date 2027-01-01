"""Joint resource frontier for the delayed network. Python >= 3.10."""
import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import inf
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "decision"))
from snapshot import START, V, F, ACT, PRICES, GOAL, common, minimal, wait

if not __debug__:
    raise RuntimeError("run without -O")


def records(q):
    return min(7, 1 << q)


def raw(q):
    return tuple(sum(((r >> i) & 1) << r for r in range(records(q)))
                 for i in range(q))


def blocks(q, out):
    """Masks of the fibres, in order of their smallest record."""
    cells = {}
    for r in range(records(q)):
        msg = sum(((w >> r) & 1) << j for j, w in enumerate(out))
        cells[msg] = cells.get(msg, 0) | (1 << r)
    return tuple(cells.values())


@cache
def cuts(q):
    """All set partitions for the unlimited computation bound."""
    parts = [()]
    for r in range(records(q)):
        parts = [p[:i] + ((p[i] if i < len(p) else 0) | (1 << r),) + p[i+1:]
                 for p in parts for i in range(len(p)+1)]
    assert len(set(parts)) == len(parts)
    return tuple(parts)


@cache
def circuits(q, depth=3):
    """BFS over available normalized truth tables. All wires vanish at r=0.
    For each (partition, #wires) save its cheapest straight-line program.
    Each LUT is an even 4-bit integer. Its bit i+2j gives the output on i,j.
    """
    level = {tuple(sorted(raw(q))): ()}
    result = {}
    for g in range(depth+1):
        nxt = {}
        for wires, net in level.items():
            for b in range(min(len(wires), q)+1):
                for out in combinations(wires, b):
                    result.setdefault((blocks(q, out), b), (net, out))
            if g == depth:
                continue
            for a, b in combinations(wires, 2):
                for lut in range(2, 16, 2):
                    w = ((a & ~b if lut & 2 else 0) |
                         (b & ~a if lut & 4 else 0) |
                         (a & b if lut & 8 else 0))
                    if w and w not in wires:
                        key = tuple(sorted((*wires, w)))
                        nxt.setdefault(key, net+((a, b, lut, w),))
        level = nxt
    return result


def groups(sites):
    profile = [sum(((x >> i & 1) ^ 1) << j for j,i in enumerate(sites)) for x in START]
    assert set(profile) == set(range(records(len(sites))))
    return {m: tuple(x for x, r in zip(START, profile) if m >> r & 1)
            for m in range(1, 1 << records(len(sites)))}


def quote(group):
    a = [V[x] for x in group]
    return min(a), max(a)


def values(sites):
    stats = {}
    for m, group in groups(sites).items():
        lo, hi = quote(group)
        assert (hi-lo) % 2 == 0
        stats[m] = ((hi-lo)//2, *(common(minimal(wait(group, t)))[0] for t in range(3)))
    for p in cuts(len(sites)):
        err, *fees = map(max, zip(*(stats[m] for m in p)))
        yield p, err, fees


def skyline(options):
    kept = {}
    for k in sorted(options):
        if not any(all(x <= y for x, y in zip(j, k)) for j in kept):
            kept[k] = options[k]
    return kept


def enumerate_rows(q, fixed=None, depth=3):
    """Vector = sensors, gates, bits, entries, error, NEGATIVE waits, fee.
    The unbounded-computation comparison uses placeholder g=0 separately."""
    gates = circuits(q, depth)
    free, bounded = {}, {}
    for sensors in ([fixed] if fixed is not None else combinations(range(7), q)):
        for p, err, fees in values(sensors):
            bits = (len(p)-1).bit_length()
            avail = [(b, gates[p,b]) for b in range(bits, q+1) if (p,b) in gates]
            for t, fee in enumerate(fees):
                if fee == inf:
                    continue
                tail = (len(p), err, -t, fee)
                free.setdefault((q, 0, bits, *tail), (sensors, p))
                for b, (net, out) in avail:
                    bounded.setdefault((q, len(net), b, *tail), (sensors, net, out))
    return skyline(bounded), skyline(free)


def project(f, ignore_entries=False, gmax=inf):
    return skyline({(q, 0, b, 0 if ignore_entries else m, e, n, c): v
                     for (q,g,b,m,e,n,c), v in f.items() if g <= gmax})


def compute():
    bounded, free = {}, {}
    for q in range(4):
        f, u = enumerate_rows(q)
        bounded.update(f)
        free.update(u)
    return skyline(bounded), skyline(free)


def policy(key, witness):
    q, g, b, m, e, neg_t, fee = key
    sensors, net, out = witness
    names = {a: 'x'+str(i+1) for a, i in zip(raw(q), sensors)}
    program = []
    for k, (a, c, lut, w) in enumerate(net):
        names[w] = 'u'+str(k+1)
        program.append([names[w], names[a], names[c], lut])
    msgs = {}
    for x in START:
        r = sum((1-(x >> i & 1)) << j for j,i in enumerate(sensors))
        code = ''.join(str(w >> r & 1) for w in out)
        msgs.setdefault(code, []).append(x)
    plans = {}
    for code, group in sorted(msgs.items()):
        lo, hi = quote(group)
        price, w = common(minimal(wait(group, -neg_t)))
        plans[code] = dict(quote=(lo+hi)//2, count=len(group), fee=price,
                           actions=''.join(map(str, w)))
    assert len(plans) == m
    return dict(sites=[i+1 for i in sensors], program=program,
                send=[names[w] for w in out], plans=plans)


def replay(key, recipe, determinant=False):
    """Re-evaluate LUTs, dates, prices and reports on all unpruned states."""
    q, g, b, m, e, neg_t, fee = key
    sites = recipe['sites']
    assert len(sites) == len(set(sites)) == q and set(sites) <= set(range(1,8))
    assert len(recipe['program']) == g and len(recipe['send']) == b
    groups_used = {}
    prices, errors = [], []
    for x in START:
        env = {'x'+str(i): 1-(x >> (i-1) & 1) for i in sites}
        for dst, a, c, lut in recipe['program']:
            assert dst not in env and 0 <= lut < 16
            env[dst] = lut >> (env[a]+2*env[c]) & 1
        msg = ''.join(str(env[n]) for n in recipe['send'])
        groups_used.setdefault(msg, []).append(x)
        plan = recipe['plans'][msg]
        y, cost = x, 0
        for _ in range(-neg_t):
            y = F[y]
        for j in map(int, plan['actions']):
            cost += PRICES[j]
            y = F[y] | ACT[j]
        assert y == GOAL and cost == plan['fee']
        prices.append(cost)
        errors.append(abs(plan['quote']-V[x]))
    assert groups_used.keys() == recipe['plans'].keys() and len(groups_used) == m
    assert (max(errors), max(prices)) == (e, fee)
    for msg, group in groups_used.items():
        plan = recipe['plans'][msg]
        assert len(group) == plan['count']
        if determinant:
            from cycles86 import rescue_audit
            w = tuple(map(int, plan['actions']))
            cert = rescue_audit(group, w, fee, wait=-neg_t)
            assert cert.ok and cert.deadline == len(w)-neg_t


def export(front):
    rows = []
    for key, witness in front.items():
        plan = policy(key, witness)
        replay(key, plan)
        q,g,b,m,e,n,c = key
        rows.append(dict(q=q,g=g,b=b,m=m,error=e,wait=-n,fee=c,**plan))
    return json.dumps(rows, ensure_ascii=False, separators=(',',':')).replace('},{"q":','},\n{"q":')+'\n'


def affordable(rows, q=3, g=3, b=3, m=7, error=6, start=0, read=0, gate=0, bit=0):
    """All feasible frontier points, including any optional idle delay.
    Nonnegative times are exact. Starting sooner permits free waiting.
    """
    if any(type(v) != int or v < 0 for v in (q,g,b,m)) or q > 3 or b > 3:
        raise ValueError("nonnegative integer caps required, q,b <= 3")
    if any(isinstance(v, (bool, float)) for v in (error,start,read,gate,bit)):
        raise TypeError("use fractions, decimal strings or integers for exact inputs")
    error, start, read, gate, bit = map(Fraction, (error,start,read,gate,bit))
    if min(error,start,read,gate,bit) < 0:
        raise ValueError("negative error or latency")
    for r in rows:
        if (r['q'] <= q and r['g'] <= g and r['b'] <= b and r['m'] <= m
                and r['error'] <= error):
            elapsed = start+read*r['q']+gate*r['g']+bit*r['b']
            if elapsed < r['wait']+1:
                yield dict(r, elapsed=str(elapsed), extra_wait=r['wait']-int(elapsed))


def solve(**kwargs):
    rows = json.loads((HERE/'frontier.json').read_text(encoding='utf-8'))
    options = affordable(rows, **kwargs)
    return min(options, key=lambda r: (r['fee'],r['error'],r['wait'],r['b'],r['g'],r['q'],r['m']),
               default=None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name, cap in [('q',3), ('g',3), ('b',3), ('m',7)]:
        parser.add_argument('--'+name, type=int, default=cap)
    for name in ('error','start','read','gate','bit'):
        parser.add_argument('--'+name, default='6' if name=='error' else '0')
    print(json.dumps(solve(**vars(parser.parse_args())), indent=2))
