"""论文 17、28、15 及第 82–84、86–93 轮的预测与计算接口。示例和假设见 MODELS.md。"""
import argparse
from fractions import Fraction
import json


def _integer(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} 必须是至少 {minimum} 的整数")


def _rational(value):
    if type(value) not in (str, int, Fraction):
        raise ValueError("请用整数、分数字符串或 Fraction，避免浮点舍入")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"无法读取有理数 {value!r}") from exc


def _ceil(a, b):
    return -(-a // b)


def aligned_exit(bits):
    """第 17 篇 §1。无噪声，观测均匀初态的前 bits 个二进制位。"""
    _integer(bits, "bits")
    power = 1 + _ceil(bits, 2)
    return dict(paper=17, bits=bits, log2_min_error=-power,
                min_error=f"1/{1 << power}" if power <= 256 else f"2^(-{power})",
                next_bit_halves_error=bits % 2 == 0,
                note="双出口等代价错判的最小平均概率。下一位若不减半，风险保持不变。")


def coupled_bits(reports, tolerance, channels):
    """第 28 篇 §1。每个通道为 (lambda, beta, b)，时间为 0 到 reports-1。"""
    _integer(reports, "reports", 1)
    e = _rational(tolerance)
    if e <= 0 or not isinstance(channels, (list, tuple)) or not channels:
        raise ValueError("容差必须为正，且至少有一个通道")
    rows, feedback = [], 0
    # (k, 1 - 7a/8, d), with the upper endpoint excluded.
    bands = [(2, Fraction(57, 64), Fraction(15, 16)),
             (3, Fraction(505, 512), Fraction(127, 128))]
    for i, channel in enumerate(channels, 1):
        if not isinstance(channel, (tuple, list)) or len(channel) != 3:
            raise ValueError("各通道需要 lambda,beta,b 三个数")
        scale, beta, b = map(_rational, channel)
        if scale <= 0:
            raise ValueError("lambda 必须为正")
        feedback += abs(b)
        ratio = e / scale
        block = None
        if ratio < 1 + abs(beta):
            block = next((k for k, lo, hi in bands
                          if lo + abs(beta) <= ratio < hi - abs(beta)), None)
            if block is None:
                raise ValueError(f"第 {i} 路容差超出定理覆盖范围，无法确定最少位数")
        rows.append(dict(block=block, bits=_ceil(reports, block) if block else 0))
    if feedback > Fraction(1, 4):
        raise ValueError("所有 |b| 之和不能超过 1/4")
    return dict(paper=28, reports=reports, tolerance=str(e), channels=rows,
                min_bits=sum(row["bits"] for row in rows),
                note="全立方体上一次定长消息的最少位数，含第 0 帧。block 为空表示该路可报零。")


def _plan(deficit, loss, cap):
    """Return a cheapest schedule, choosing the shorter one in a tie."""
    gain_cap = cap - loss
    g = max(_ceil(deficit, gain_cap), _ceil(deficit, loss))
    options = []
    for h in (g, g - 1):
        if h * gain_cap < deficit:
            continue
        q, rem = divmod(deficit, h)
        runs = [dict(steps=count, protect_first=loss + gain)
                for count, gain in ((h - rem, q), (rem, q + 1)) if count]
        cost = sum(run["steps"] * run["protect_first"] ** 2 for run in runs)
        options.append((cost, h, runs))
    cost, steps, runs = min(options)
    return dict(cost=cost, steps=steps, runs=runs)


def threshold_recovery(base, extra, active_extra, loss, cap, budget, observe=1):
    """第 15 篇共同输入网络。base 的各组为 (权重, 总数, 初始开启数)。"""
    for name, value in (("extra", extra), ("active_extra", active_extra),
                        ("loss", loss), ("cap", cap), ("budget", budget)):
        _integer(value, name)
    _integer(observe, "observe", 1)
    if not 1 <= loss < cap <= extra or active_extra > extra:
        raise ValueError("需 1 ≤ loss < cap ≤ extra，且 active_extra ≤ extra")
    if not isinstance(base, (list, tuple)) or not base:
        raise ValueError("请提供至少一组基础站点")
    weights, total, z = [], extra, active_extra
    for group in base:
        if not isinstance(group, (tuple, list)) or len(group) != 3:
            raise ValueError("各基础组需要 weight,count,active 三个整数")
        weight, count, active = group
        _integer(weight, "weight", 1)
        _integer(count, "count", 1)
        _integer(active, "active")
        if active > count:
            raise ValueError("基础组开启数不能超过总数")
        weights.append((weight, count))
        total += weight * count
        z += weight * active
    threshold = total - extra + loss
    # Unit sites can fill every unused slot among the cap heaviest sites.
    heaviest, left = cap, cap
    for weight, count in sorted(weights, reverse=True):
        take = min(count, left)
        heaviest += take * (weight - 1)
        left -= take
    if heaviest >= threshold:
        raise ValueError("最重 cap 个站点的总权重必须严格小于基础阈值")

    # Passive station experiment at dates 1,...,observe, separate from recovery.
    span = total - threshold
    short, long_count = divmod(span, loss)
    stations = ((loss - long_count) * _ceil(short, observe)
                + long_count * _ceil(short + 1, observe))
    answer = dict(paper=15, initial_weight=z, threshold=threshold, total=total,
                  budget=budget, natural_all_on=z == total, loss_date=None,
                  plan_now=None, latest_waits=None, plan_after_wait=None,
                  passive_dates=observe, min_fixed_stations=stations + int(stations * observe == span))
    if z == total:
        return dict(answer, plan_now=dict(cost=0, steps=0, runs=[]),
                    note="初态已全开且保持全开，无需干预。")
    if z < threshold:
        return dict(answer, loss_date=0, note="初态已不可恢复，任何预算都无法全开。")

    tau = 1 + (z - threshold) // loss
    answer.update(loss_date=tau, plan_now=_plan(total - z, loss, cap))
    if answer["plan_now"]["cost"] > budget:
        return dict(answer, note="仍可恢复，但立即启动的最低费用也超过预算。")
    lo, hi = 0, tau
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _plan(total - z + mid * loss, loss, cap)["cost"] <= budget:
            lo = mid
        else:
            hi = mid
    return dict(answer, latest_waits=lo, plan_after_wait=_plan(total - z + lo * loss, loss, cap),
                note="可先等待 latest_waits 个完整时步，再在下一次自然更新后启动保护。")


def three_body(budget=8, position=None, velocity=None, wait=0):
    """R82. Optional time-zero readings are signed deviations from the center."""
    from supplements.uncertainty.verify import X, V, EX, EV, DT, GRID, T, S, E, D, distance
    _integer(budget, "budget")
    when = _rational(wait)
    if not 0 <= when <= DT:
        raise ValueError("等待时间必须位于 0 至 1/64")
    def band(value, radius, noise):
        if value is None:
            return -radius, radius
        x = _rational(value)
        lo, hi = max(-radius, x-noise), min(radius, x+noise)
        if lo > hi:
            raise ValueError("读数和先验范围没有交集")
        return lo, hi
    x, v = band(position, X, EX), band(velocity, V, EV)
    worst = (x[0], v[0])
    cap = min(budget,8)
    i, k = int(when*GRID), -((-when*GRID)//1)
    # Increasing delay hurts. Bound an off-grid query using both neighbors.
    def result(j, early, late):
        if distance(*worst,j,late)-E >= D:
            return True
        if distance(*worst,j,early)+E < D:
            return False
        return None
    checks = [result(j,i,k) for j in range(9)]
    lo = next((j for j,r in enumerate(checks) if r is not False), None)
    hi = next((j for j,r in enumerate(checks) if r is True), None)
    def deadline():
        left, right = 0,T
        if result(cap,0,0) is not True:
            return None
        while right-left>1:
            mid=(left+right)//2
            r=result(cap,mid,mid)
            if r is True:
                left=mid
            elif r is False:
                right=mid
            else:
                left,right=mid-1,mid+1
                while left>0 and result(cap,left,left) is not True:
                    left-=1
                while right<T and result(cap,right,right) is not False:
                    right+=1
                break
        return [str(Fraction(n,GRID)) for n in (left,right)]
    return dict(round=82, wait=str(when), budget=budget, cap=cap,
                position_interval=list(map(str,x)), velocity_interval=list(map(str,v)),
                min_cost=hi if lo==hi else None,
                cost_status="infeasible" if lo is None else ("exact" if lo==hi else "unresolved"),
                feasible_at_wait=checks[cap], deadline_interval=deadline(),
                feasible_at_zero=result(cap,0,0),
                note="固定方向单次脉冲。最晚期限区间左端可行，右端失败。边界未决时请勿把空值当作无解。")


def three_direction(rows, budget=8, wait=0, window=False):
    """R83. A finite list of correlated (axis x, y, z, delta, nu) scenarios."""
    from supplements.direction.solver import solve
    if not isinstance(rows,(tuple,list)) or not all(isinstance(r,(tuple,list)) for r in rows):
        raise ValueError("Provide a list of scenarios")
    return solve(rows,budget,wait,window)


def serial_rescue(mode, latency, start=0):
    """R84. Exact initial quote and open-loop rescue after serial transmission."""
    from supplements.frontier.joint import solve
    return solve(mode, latency, start)


def joint_rescue(q=3, g=3, b=3, m=7, error=6, start=0, read=0, gate=0, bit=0):
    """R86. Return a joint quote and recovery policy, or None if infeasible."""
    from supplements.unified.unified86 import solve
    return solve(q=q, g=g, b=b, m=m, error=_rational(error), start=_rational(start),
                 read=_rational(read), gate=_rational(gate), bit=_rational(bit))


def reuse(core, counts, bits, prep):
    """Independent online jobs sharing one AND, with paid cache setup."""
    from supplements.exchange.exchange87 import shared
    if not isinstance(counts,(tuple,list)):
        raise ValueError("counts 必须是正整数列表")
    return shared(core,counts,bits,prep)


def exchange(ranks, inputs, bits, labels=None, reads=None):
    """Minimum gates to transmit all graph differences with free decoding."""
    from supplements.exchange.exchange87 import graph
    if not isinstance(ranks,(tuple,list)):
        raise ValueError("ranks 必须是正整数列表")
    return graph(ranks,inputs,bits,labels=labels,reads=reads)


def multibit(k=7, bits=5):
    """Exact worst online depths for the family of 36 affine requests."""
    from supplements.exchange.Multibit import report
    return report(k, bits)


def forecast7(before=3, bits=1, closed=None):
    """Exact adaptive probe budget and certified trees for one future update."""
    from pathlib import Path
    _integer(before,"before")
    _integer(bits,"bits")
    data = json.loads((Path(__file__).parent/"supplements/exchange/network.json").read_text(encoding="utf8"))
    ans = data["adaptive"][f"{min(before,5)},{min(bits,5)}"]
    if closed is not None:
        if (not isinstance(closed,(tuple,list)) or len(closed)>2 or
                any(type(j) is not int or not 1<=j<=7 for j in closed)
                or len(set(closed))!=len(closed)):
            raise ValueError("至多两个不同的关闭位置，范围 1 到 7")
        def walk(tree):
            path = []
            while isinstance(tree,list):
                j = tree[0]
                path.append(j)
                tree = tree[2 if j in closed else 1]
            return tree,path
        msg,early = walk(ans["generate"])
        outcome,late = walk(ans["predict"][msg])
        ans.update(message=msg,paths=[early,late],
                   next_open=[j+1 for j in range(7) if outcome>>j&1])
    return ans


def gap(bits=2, independent=False):
    """Strict separation examples. Width changes can change the instance."""
    from supplements.frontiers import Two, Lift
    _integer(bits,"bits",2)
    if type(independent) is not bool:
        raise ValueError("independent must be a boolean")
    if independent and bits<4:
        raise ValueError("独立输入例从四位开始，二到三位尚未判定")
    ans=Two.report() if bits==2 else Lift.report(bits,independent)
    return dict(independent=independent, **{k:ans[k] for k in
        ("bits","inputs","probes","requests","online","affine","nonlinear_gain")})


def refresh(n=24, rate=2, write=18, horizon=25, extra=0, bits=1):
    """Optimal paid writes for cyclic independent updates."""
    from supplements.frontiers.Dynamic import refresh as compute
    return compute(n,rate,write,horizon,extra,bits)


def memory7(period=None, closed=None, at=0):
    """Permanent labels vs rewrites, with optional one-step policy replay."""
    from supplements.frontiers.Replay import replay
    return replay(period,closed,at)


def few(masks,bits=2,budgets=None):
    """R89. Exact independent-bit depth and linear recovery for small families."""
    from supplements.renewal.Few import solve
    return solve(masks,bits,budgets)


def renewal(n=24,write=12):
    """R89. Prices under parity-dependent renewal, three epochs."""
    from supplements.renewal.Renew import switch
    return switch(n,write)


def shock7(masks=None,labels=4,period=None):
    """R89. Mask list: clockless. Omitted masks: unrestricted shocks with given clock."""
    from supplements.renewal.Shock import clock_rate, report
    if masks is None:
        return clock_rate(period,labels)
    if period is not None:
        raise ValueError("period applies only to the unrestricted closure menu")
    return report(masks,labels)


def core9(masks):
    """R90. All parity requests on 9 bits. Linear feasibility at radius three."""
    from supplements.lifetime.Core import code
    return code(masks)


def lifetime7(menu="single",labels=5):
    """R90. Exact cap plus worst trace for the supplied optimal table."""
    from supplements.lifetime.Budget import report
    return report(menu,labels)


def clock10(horizon=100,period=None,labels=3):
    """R90. Optimal rate and finite-horizon cost of an explicit policy."""
    from supplements.lifetime.Rate import price,track
    ans=price(period,labels)
    ans.update(horizon=horizon,period=period,labels=labels,
               policy_cost=track(horizon,period,labels))
    return ans


def price7(labels=5,write="1",menu="single",period=1):
    """R91. Worst joint price of reads and writes on the same trajectory."""
    from supplements.pricing.Clock import solve
    w=_rational(write)
    price=solve(labels,w,menu,period)
    return dict(labels=labels,write=str(w),menu=menu,period=period,price=str(price))


def limit7(labels=6,beta="3/4"):
    """R91. Clockless worst read rate under a hard worst write-rate cap."""
    from supplements.pricing.Hard import plan
    _integer(labels,"labels",4)
    q=_rational(beta)
    v,cycle=plan(labels,q)
    return dict(labels=labels,beta=str(q),reads=str(v) if v is not None else None,
                cycle=list(cycle) if cycle else None)


def tree9(labels):
    """R91. Check one two-bit partition against every parity request."""
    from supplements.pricing.Nine import feasible,affine
    if not isinstance(labels,(list,tuple)):
        raise ValueError("需要 512 个整数标签")
    hits=feasible(labels)
    pair=affine(hits)
    return dict(masks=[s for s in range(512) if hits>>s&1],
                basis=list(pair) if pair else None,separation=pair is None)


def core12():
    """R92. Recompute covers and all unlabelled partitions from the catalog."""
    from supplements.exchange92.Cells import report
    return json.loads(json.dumps(report()))


def clock3(horizon=10000,write=1):
    """R92. Three constant histories. Exhibit a prefix-bounded two-tag schedule."""
    from supplements.exchange92.General import schedule,peak
    _integer(horizon,"horizon",1)
    write=_rational(write)
    if write<=0:
        raise ValueError("改写单价须为正")
    plan=schedule(horizon,write)
    return dict(horizon=horizon,write=str(write),finite_zero_rate="1",full_zero_rate="2/3",
                worst_prefix_excess=str(peak(plan,write)/3),
                blocks=[[length,list(tags)] for length,tags in plan])


def horizon(alpha="1",budget=8,tolerance="1/2000"):
    """R93. Coupled prediction and intervention dates for an R82 sub-box."""
    from supplements.horizon.Newton import analyze
    return analyze(alpha,budget,tolerance)


def inverse(horizon="1/100",budget=8):
    """R93. Infer costs across compact subsets from the exact forecast deadline."""
    from supplements.horizon.Inverse import inverse as bound
    return bound(horizon,budget)


def fold(h="1/4096",a="1/2",end=7,day=4,budget="1/50"):
    """R93. Exact interval enclosure for the controlled Chebyshev map."""
    from supplements.horizon.Fold import bounds,deadline
    h,a,budget=map(_rational,(h,a,budget))
    err,price=bounds(h,a,end,day)
    return dict(day=day,forecast_error=list(map(str,err)),
                minimum_cost=None if price is None else list(map(str,price)),
                already_unsafe=price is None,deadline=list(deadline(h,a,end,budget)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="model", required=True)
    exit_cmd = commands.add_parser("exit", help="17 · 无噪声对齐双出口的平均错判风险")
    exit_cmd.add_argument("bits", type=int, help="已读取的二进制位数")
    bits_cmd = commands.add_parser("coupled", help="28 · 耦合系统的最小定长消息")
    bits_cmd.add_argument("reports", type=int, help="报告帧数，含第 0 帧")
    bits_cmd.add_argument("tolerance", help="逐分量绝对误差容限，如 1/8")
    bits_cmd.add_argument("--channel", action="append", required=True, metavar="LAMBDA,BETA,B",
                          help="逗号分隔的通道参数，每路重复一次")
    net_cmd = commands.add_parser("recovery", help="15 · 共同输入阈值网络的恢复计划和固定观测数")
    net_cmd.add_argument("--base", action="append", required=True, metavar="WEIGHT,COUNT,ACTIVE",
                         help="基础组的权重、总数和开启数，每组重复一次")
    for flag, help_text in (("extra", "额外站点数"), ("active-extra", "开启的额外站点数"),
                            ("loss", "中间状态的每步净损失"), ("cap", "每步保护数上限"),
                            ("budget", "总预算")):
        net_cmd.add_argument("--" + flag, type=int, required=True, help=help_text)
    net_cmd.add_argument("--observe", type=int, default=1, help="独立被动观测的时步数，默认 1")
    body = commands.add_parser("three-body", help="R82 · 有界初态误差下的最晚干预时间")
    body.add_argument("--budget", type=int, default=8)
    body.add_argument("--position", help="时零位置偏差读数，误差 ±0.00002")
    body.add_argument("--velocity", help="时零径向速度偏差读数，误差 ±0.001")
    body.add_argument("--wait", default="0", help="模型时间，支持分数，如 1/128")
    dir_cmd = commands.add_parser("direction", help="R83 · 相关初态与共同方向")
    dir_cmd.add_argument("--state",action="append",required=True,help="ax,ay,az,delta,nu，每个情景重复一次")
    dir_cmd.add_argument("--budget",type=int,default=8)
    dir_cmd.add_argument("--wait",default="0")
    dir_cmd.add_argument("--window",action="store_true",help="二分本预算的最晚行动时刻")
    serial = commands.add_parser("serial", help="R84 · 七群体的报价、通信耗时与最小救援费")
    serial.add_argument("--mode", required=True, choices=("fixed", "prefix", "probe"))
    serial.add_argument("--latency", required=True, help="每位用时，支持分数")
    serial.add_argument("--start", default="0", help="发送前的固定处理时间")
    joint = commands.add_parser("joint", help="R86 · 预测、计算、存储与救援的联合预算")
    for name, cap, what in (("q",3,"固定测点"),("g",3,"二输入门"),("b",3,"定长位数"),("m",7,"有效码字")):
        joint.add_argument("--"+name, type=int, default=cap, help=what+"上限")
    for name, what in (("error","报价容差"), ("start","固定耗时"), ("read","每处读取耗时"),
                       ("gate","每门耗时"), ("bit","每位耗时")):
        joint.add_argument("--"+name, default="6" if name=="error" else "0", help=what)
    cache = commands.add_parser("reuse", help="R87 · 共享中间结果的净节省")
    for name in ("core","bits","prep"):
        cache.add_argument("--"+name,type=int,required=True)
    cache.add_argument("--counts",required=True,help="各请求次数，逗号分隔")
    graph = commands.add_parser("exchange", help="R87 · 重叠比较的发送门数")
    graph.add_argument("--ranks",required=True,help="各分量顶点数减一，逗号分隔")
    for name in ("inputs","bits","labels","reads"):
        graph.add_argument("--"+name,type=int,required=name in ("inputs","bits"))
    multi = commands.add_parser("multibit", help="R87 · 36 项请求的多位摘要与最坏读取")
    multi.add_argument("--k", type=int, default=7, help="第一块长度，至少 7")
    multi.add_argument("--bits", type=int, default=5, help="预存位数，默认 5")
    future = commands.add_parser("forecast7", help="R87 · 七群体预测的最少后续读取")
    future.add_argument("--before",type=int,default=3)
    future.add_argument("--bits",type=int,default=1)
    future.add_argument("--closed",help="初始关闭位置，逗号分隔。0 表示全开")
    width = commands.add_parser("gap",help="R88 · 非线性与仿射摘要的严格分离例")
    width.add_argument("--bits",type=int,default=2)
    width.add_argument("--independent",action="store_true",help="只读独立原始位，示例至少四位")
    timing = commands.add_parser("refresh",help="R88 · 环形更新的最优写入计划")
    for key,val in (("n",24),("rate",2),("write",18),("horizon",25),("extra",0),("bits",1)):
        timing.add_argument("--"+key,type=int,default=val)
    mem = commands.add_parser("memory7",help="R88 · 七群体的时钟、记录和改写")
    mem.add_argument("--period",type=int,help="时钟周期，1 为无时钟，省略则为完整时刻")
    mem.add_argument("--closed",help="初始关闭位置，逗号分隔，0 表示全开")
    mem.add_argument("--at",type=int,default=0,help="预测下一步的当前时刻，从 0 开始")
    small = commands.add_parser("few",help="R89 · 独立原始位及少量奇偶请求")
    small.add_argument("--masks",required=True,help="请求掩码，逗号分隔")
    small.add_argument("--bits",type=int,default=2)
    small.add_argument("--budgets",help="各请求的预算，逗号分隔")
    renew = commands.add_parser("renewal",help="R89 · 三期条件更新的精确定价")
    renew.add_argument("--n",type=int,default=24)
    renew.add_argument("--write",type=int,default=12)
    shock = commands.add_parser("shock7",help="R89 · 七群体反复冲击的长期改写率")
    mode = shock.add_mutually_exclusive_group()
    mode.add_argument("--masks",help="无时钟下的掩码列表，逗号分隔，自动加入 0")
    mode.add_argument("--period",type=int,help="任意关停下的时钟周期，省略表示完整时刻")
    shock.add_argument("--labels",type=int,default=4)
    core = commands.add_parser("core9",help="R90 · 九位数据的两位线性摘要和三读构造")
    core.add_argument("--masks",required=True,help="九位请求掩码，逗号分隔")
    lifetime = commands.add_parser("lifetime7",help="R90 · 七群体最少总改写次数")
    lifetime.add_argument("--menu",choices=("single","joint"),default="single")
    lifetime.add_argument("--labels",type=int,default=5)
    clock = commands.add_parser("clock10",help="R90 · 十状态时钟价格和累计改写")
    clock.add_argument("--horizon",type=int,default=100)
    clock.add_argument("--period",type=int,help="时钟周期，省略表示完整时刻")
    clock.add_argument("--labels",type=int,default=3)
    price = commands.add_parser("price7",help="R91 · 七群体同轨道读写合价")
    price.add_argument("--menu",choices=("single","joint"),default="single")
    price.add_argument("--labels",type=int,default=5)
    price.add_argument("--write",default="1")
    price.add_argument("--period",default="1",help="正整数，或 full 代表完整时刻")
    limit = commands.add_parser("limit7",help="R91 · 七群体硬改写率上限")
    limit.add_argument("--labels",type=int,default=6)
    limit.add_argument("--beta",default="3/4")
    tree = commands.add_parser("tree9",help="R91 · 检验一个指定的两位非线性摘要")
    tree.add_argument("--labels",required=True,help="依次给出 512 个 0 至 3 的数字，连续书写")
    commands.add_parser("core12",help="R92 · 十二条请求与核心九项的全部分组")
    three = commands.add_parser("clock3",help="R92 · 三条静止历史的前缀轮换")
    three.add_argument("--horizon",type=int,default=10000)
    three.add_argument("--write",default="1")
    dates = commands.add_parser("horizon",help="R93 · 三体预测与最晚干预")
    dates.add_argument("--alpha",default="1",help="误差盒的缩放系数，0 到 1")
    dates.add_argument("--budget",type=int,default=8)
    dates.add_argument("--tolerance",default="1/2000")
    inv = commands.add_parser("inverse",help="R93 · 从精确预测期限反推费用范围")
    inv.add_argument("--horizon",default="1/100")
    inv.add_argument("--budget",type=int,default=8)
    chaos = commands.add_parser("fold",help="R93 · 切比雪夫映射的预测误差和延迟代价")
    chaos.add_argument("--h",default="1/4096")
    chaos.add_argument("--a",default="1/2")
    chaos.add_argument("--end",type=int,default=7)
    chaos.add_argument("--day",type=int,default=4)
    chaos.add_argument("--budget",default="1/50")
    args = vars(parser.parse_args())
    model = args.pop("model")
    try:
        direct={"horizon":horizon,"inverse":inverse,"fold":fold,"core12":core12,"clock3":clock3}
        if model in direct:
            output=direct[model](**args)
        elif model=="price7":
            if args["period"]!="full":
                args["period"]=int(args["period"])
            output=price7(**args)
        elif model=="limit7":
            output=limit7(**args)
        elif model=="tree9":
            output=tree9(list(map(int,args["labels"])))
        elif model in ("lifetime7","clock10"):
            output=(lifetime7 if model=="lifetime7" else clock10)(**args)
        elif model in ("few","shock7","core9"):
            for k in ("masks","budgets"):
                if args.get(k) is not None:
                    args[k]=[int(x) for x in args[k].split(",")]
            output={"few":few,"shock7":shock7,"core9":core9}[model](**args)
        elif model == "renewal":
            output=renewal(**args)
        elif model == "gap":
            output = gap(**args)
        elif model == "refresh":
            output = refresh(**args)
        elif model == "memory7":
            if args["closed"] is not None:
                args["closed"] = [] if args["closed"]=="0" else [int(x) for x in args["closed"].split(",")]
            output = memory7(**args)
        elif model == "reuse":
            args["counts"] = [int(x) for x in args["counts"].split(",")]
            output = reuse(**args)
        elif model == "exchange":
            args["ranks"] = [int(x) for x in args["ranks"].split(",")]
            output = exchange(**args)
        elif model == "multibit":
            output = multibit(**args)
        elif model == "forecast7":
            if args["closed"] is not None:
                args["closed"] = [] if args["closed"]=="0" else [int(x) for x in args["closed"].split(",")]
            output = forecast7(**args)
        elif model == "joint":
            output = joint_rescue(**args)
        elif model == "serial":
            output = serial_rescue(**args)
        elif model == "direction":
            output = three_direction([row.split(",") for row in args.pop("state")], **args)
        elif model == "three-body":
            output = three_body(**args)
        elif model == "exit":
            output = aligned_exit(**args)
        elif model == "coupled":
            output = coupled_bits(channels=[s.split(",") for s in args.pop("channel")], **args)
        else:
            args["base"] = [tuple(map(int, s.split(","))) for s in args["base"]]
            output = threshold_recovery(**args)
        print(json.dumps(output, ensure_ascii=False, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
