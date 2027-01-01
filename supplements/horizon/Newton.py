"""R93. Prediction, last pulse and cost on the nested R82 Newton boxes.

All interval endpoints are rational. The imported inertial Taylor recurrence
uses outward-rounded integers at 160 fractional bits. Python 3.10+.
"""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

# R82 uses a sibling import from certified_series.py.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "uncertainty"))
try:
    import segments as seg
finally:
    sys.path.pop(0)

if not __debug__:
    raise RuntimeError("Enable assertions")
T, D = seg.T, seg.D
X, V, EPS = Q(1, 2500), Q(1, 100), Q(1, 2000)
A, B = Q(99, 100), Q(1009, 1000)
SLOW, FAST = Q(8, 1000), Q(12, 1000)
N = 64
RESOLUTION = Q(1, 2**46)


def constants():
    size = (X+T*V)/(1-35*T*T)
    rate = (70*T + Q(3, 2)/Q(72, 100))/(1-35*T*T)
    assert rate < Q(321, 100)
    assert Q(999, 1000)-rate*T > Q(948, 1000)
    mix = (70*T + Q(3, 2)/Q(72, 100))*size
    assert Q(999, 1000)*V-mix > SLOW
    assert V+mix < FAST
    d_tau = B*(X+T*V)/(A*Q(3, 64))
    assert d_tau < Q(13, 1000)
    assert A*X - FAST*Q(13, 1000) == Q(24, 100000)
    assert seg.tails(T, N)[0] < Q(13, 10**21)
    assert seg.tails(T, N)[1] < Q(55, 10**18)


def _rational(v):
    if type(v) not in (Q, str, int):
        raise ValueError("use an integer, a fraction or an exact decimal string")
    try:
        return Q(v)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational number") from exc


@lru_cache(maxsize=24)
def _start(b, j=0):
    assert -1 <= b <= 1 and 0 <= j <= 8
    q = ((0, 0, 0), (Q(3, 4)+b*X, 0, 0), (0, 1, 0))
    v = ((0, 0, 0), (Q(-1, 4)+b*V+Q(j, 64), Q(1, 5), Q(1, 7)),
         (Q(1, 3), 0, Q(-1, 6)))
    return seg.series(*([[seg.enc(a) for a in line] for line in mat]
                        for mat in (q, v)), N)


def _distance(series, t):
    edge = seg.edge(seg.at(series, t), 0, 1)
    lo, hi = seg.sqrt_enc(seg.square(edge))
    return Q(lo, seg.S), Q(hi, seg.S)


@lru_cache(maxsize=256)
def _error(a, t):
    """Worst first-edge prediction error through time t."""
    if a == 0 or t == 0:
        return a*X, a*X
    lo, hi = _distance(_start(a), t)
    l, h = _distance(_start(-a), t)
    return max(a*X, (lo-h)/2), (hi-l)/2


@lru_cache(maxsize=256)
def _surplus(a, j, t):
    """Worst terminal distance minus the safety floor."""
    assert 0 <= t <= T and 0 <= j <= 8
    if t == 0:
        series = _start(-a, j)
    elif j == 0 or t == T:
        series = _start(-a)
        t = 0
    else:
        s = _start(-a)
        q, v = seg.at(s, t), seg.at(s, t, True)
        v[1][0] = seg.add(v[1][0], seg.enc(Q(j, 64)))
        series = seg.series(q, v, N)
    lo, hi = _distance(series, T-t)
    return lo-D, hi-D


def _root(f, right, slope):
    """Enclose a falling crossing clipped to [0, right].

    f'(x) <= -slope. The secant proposes evaluations only. Bounds use signs
    and distance-to-root inequalities even when an evaluated sign is unclear.
    """
    assert slope > 0
    left = Q(0)
    low, high = left, right
    left_v, right_v = f(left)[0], f(right)[1]
    if left_v <= 0:
        high = min(high, max(Q(0), f(left)[1])/slope)
    if right_v >= 0:
        low = max(low, right+min(Q(0), f(right)[0])/slope)
    if left_v <= 0 or right_v >= 0:
        assert low <= high
        return low, high
    for _ in range(24):
        x = left+(right-left)*left_v/(left_v-right_v)
        x = Q(round(x*2**54), 2**54)
        if not low < x < high:
            x = (low+high)/2
        bottom, top = f(x)
        low = max(low, x+min(Q(0), bottom)/slope)
        high = min(high, x+max(Q(0), top)/slope)
        assert low <= high
        if high-low <= RESOLUTION or bottom <= 0 <= top:
            break
        if bottom > 0:
            left, left_v = x, bottom
        else:
            right, right_v = x, top
    return low, high


def _predict(a, eps):
    if eps < a*X:
        return None
    if a == 0:
        return T, T

    def slack(t):
        lo, hi = _error(a, t)
        return eps-hi, eps-lo
    return _root(slack, T, SLOW*a)


def _minimum(a):
    lo, hi = -1, 8
    assert _surplus(a, hi, Q(0))[0] > 0
    while hi > lo+1:
        j = (lo+hi)//2
        lower, upper = _surplus(a, j, Q(0))
        if lower >= 0:
            hi = j
        elif upper < 0:
            lo = j
        else:
            return None
    return hi


def _deadline(a, j):
    lower, upper = _surplus(a, j, Q(0))
    if upper < 0:
        return "impossible", None
    if lower < 0:
        return "unresolved", None
    assert j >= 3 and _surplus(a, j, T)[1] < 0
    return "feasible", _root(lambda t: _surplus(a, j, t), T, A*Q(j, 64))


def _threshold(a, deadline):
    """E evaluated at the last action, also defined at alpha zero by continuity."""
    return _error(a, deadline[0])[0], _error(a, deadline[1])[1]


def _crossing(j, eps):
    """First box admitting a wait, given a crossing strictly inside (0,1)."""
    assert 6 <= j <= 8
    def slack(a):
        status, deadline = _deadline(a, j)
        assert status == "feasible"
        lo, hi = _threshold(a, deadline)
        return eps-hi, eps-lo
    assert slack(Q(0))[0] > 0 > slack(Q(1))[1]
    return _root(slack, Q(1), Q(24, 100000))


def _text(interval):
    return None if interval is None else [str(z) for z in interval]


def analyze(alpha="1", budget=8, tolerance="1/2000"):
    """One fixed R82 box, budget and reporting tolerance. JSON-safe result.

    can_wait means that postponing the pulse until the prediction deadline
    still permits guaranteed safety. It is null when no prediction is possible
    even at zero or the interval evidence is inconclusive.
    """
    a, eps = _rational(alpha), _rational(tolerance)
    if not 0 <= a <= 1 or eps < 0 or type(budget) is not int or not 0 <= budget <= 8:
        raise ValueError("0 <= alpha <= 1, tolerance >= 0, integer budget in 0..8")
    pred = _predict(a, eps)
    status, deadline = _deadline(a, budget)
    threshold = can_wait = None
    if deadline is not None:
        threshold = _threshold(a, deadline)
        if pred is not None:
            if pred[0] > deadline[1] or a == 0 or eps > threshold[1]:
                can_wait = False
            elif pred[1] <= deadline[0] or eps <= threshold[0]:
                can_wait = True
    elif pred is not None and status == "impossible":
        can_wait = False
    return dict(alpha=str(a), budget=budget, tolerance=str(eps),
                immediate_cost=_minimum(a), budget_status=status,
                prediction_interval=_text(pred), deadline_interval=_text(deadline),
                critical_tolerance_interval=_text(threshold) if a > 0 else None,
                can_wait=can_wait)


def _show(interval):
    return seg.out(*interval, places=13)


def _read(data, field):
    return tuple(map(Q, data[field]))


def main():
    constants()
    print("Newton boxes, degree", N, "fraction bits", seg.S.bit_length()-1)
    assert _minimum(Q(0)) == 3 and _minimum(Q(1)) == 6
    switches = []
    for j in (3, 4, 5):
        f = lambda a: _surplus(a, j, Q(0))
        assert f(Q(0))[0] > 0 > f(Q(1))[1]
        switch = _root(f, Q(1), A*(X+T*V))
        assert switch[1]-switch[0] <= RESOLUTION
        print("Immediate", j, "last alpha", _show(switch))
        switches.append(switch)
    assert all(x[1] < y[0] for x, y in zip(switches, switches[1:]))

    def remaining(a):
        lo, hi = _error(a, T)
        return EPS-hi, EPS-lo
    assert remaining(Q(0))[0] > 0 > remaining(Q(1))[1]
    full = _root(remaining, Q(1), A*(X+T*V))
    assert full[1]-full[0] <= RESOLUTION
    print("Prediction through T last alpha", _show(full))

    early = analyze("0")
    assert early["can_wait"] is False
    end0 = _read(early, "deadline_interval")
    assert end0[1]-end0[0] <= RESOLUTION
    print("Exact center j=8 last time", _show(end0))
    for j, tick in [(6, 2657709802379838), (7, 4850032810084268), (8, 6494730910575780)]:
        row = analyze("1", j)
        pred = _read(row, "prediction_interval")
        last = _read(row, "deadline_interval")
        bound = _read(row, "critical_tolerance_interval")
        assert row["can_wait"] is False and row["immediate_cost"] == 6
        assert all(h-l <= RESOLUTION for l, h in (pred, last, bound))
        assert last[0] < Q(tick+1, 2**60) and last[1] > Q(tick, 2**60)
        assert X < bound[0] < bound[1] < EPS
        print("Full box", j, "P", _show(pred), "last", _show(last), "critical tolerance", _show(bound))
    gap = pred[0]-last[1], pred[1]-last[0]
    assert T-end0[1] > gap[1] and gap[0] > 0
    print("Minimum P minus last on all boxes and feasible budgets", _show(gap))
    assert analyze("1", 5)["budget_status"] == "impossible"
    assert analyze("1", 6, "0.00039")["prediction_interval"] is None
    assert analyze("1", 6, "0.0004")["can_wait"] is True
    assert analyze("1", 6, "0.00044")["can_wait"] is False
    assert analyze("1", 7, "0.00044")["can_wait"] is True
    for j in (7, 8):
        cross = _crossing(j, Q("0.00044"))
        assert cross[1]-cross[0] < Q(1, 10**10)
        print("Tolerance 0.00044 budget", j, "first alpha to wait", _show(cross))
    print("PASS cost steps, first-crossing comparisons and budget distinction at 0.00044")


if __name__ == "__main__":
    main()
