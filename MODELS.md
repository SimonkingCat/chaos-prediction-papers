# 计算接口

[首页](README.md) · [预测期限与费用](#horizon) · [方向误差](#direction) · [通信时延](#serial) · [联合决策](#joint) · [信息与计算](#exchange) · [十二项判定](#exchange92)

在根目录使用 Python 3.10 或更高版本，仅需标准库。命令行输出 JSON，函数返回同结构的字典。输入越界时，命令行以非零状态退出，函数抛出 `ValueError`。

```sh
python3 models.py --help
python3 models.py recovery --help
python3 -B -m unittest -v test_models
```

<a id="horizon"></a>

## R93 · 预测与行动

~~~sh
python3 -B models.py horizon
python3 -B models.py horizon --alpha 1 --budget 7 --tolerance 0.00044
python3 -B models.py inverse --horizon 0.011 --budget 8
python3 -B models.py fold --h 1/4096 --a 1/2 --end 7 --day 4 --budget 1/50
~~~

默认算例中，`prediction_interval` 给出预测期限，`deadline_interval` 给出最晚干预时间。两者以分数区间输出。`immediate_cost=6` 表示立即行动最低需六档，`can_wait=false` 表示八档预算也无法等到预测期限。

| 函数 | 已知输入 | 返回值与边界 |
|---|---|---|
| [horizon](supplements/horizon/Newton.md) | 原三体误差盒比例 0 到 1，整数预算 0 至 8，非负容差 | 预测与最后行动时间区间、立即最低价、临界容差和能否等到预测期限。can_wait 为空表示时零无法预报或边界未决 |
| [inverse](supplements/horizon/Inverse.md) | 相容集为原盒任意非空紧子集，容差固定 0.0005，已知精确预测期限及 6 至 8 档预算 | 可能的立即成本集合和最后行动时间外界。只接收已认证范围内的未截断期限。费用分界的数值区间内保留未决 |
| [fold](supplements/horizon/Fold.md) | 相位宽 h、安全线参数 a、末日 end、出手日 day 和预算 | 自然误差与最低费用区间、最晚日期的下界和上界。若已失守则费用为空，末日为 −1 表示无解 |

数值区间端点用确切分数字符串给出。三体使用模型时间，混沌映射按离散步计。更多接口见[任务表](USAGE.md)。

<a id="exchange92"></a>

## R92 · 十二条请求与时钟的价值

~~~sh
python3 -B models.py core12
python3 -B models.py clock3 --horizon 10000 --write 1
~~~

**core12()**　从[151 类消息组](supplements/exchange92/Twelve.md)重新求每类能回答的全部奇偶请求、线性覆盖及八种扩展的划分数。partitions 不计四个标签的排列，mixed 只计包含非仿射组的划分。重建代表清单需运行[完整复核](supplements/exchange92/run.py)。

**clock3(horizon=10000,write=1)**　给[三条静止历史](supplements/exchange92/Three.md)的两标签轮换方案。输入正整数时长、正有理改写单价。blocks 依次给段长和三条历史的标签。worst_prefix_excess 为该方案对所有停点的最大费用超出 2t/3 的量，属于可实现上界。零长期写率下，有限模时钟和完整时钟的精确长期最坏读率分别见 finite_zero_rate、full_zero_rate。

其他有限系统可直接调用 [General.py](supplements/exchange92/General.py) 的 solve 和 full，输入、返回值和精确条件见[一般定理](supplements/exchange92/General.md)。七群体可继续使用 limit7。

<a id="pricing"></a>

## R91 · 同一轨道上的读写价格与自适应三读

[研究总览](supplements/pricing/README.md) · [时钟价格](supplements/pricing/Clock.md) · [改写率](supplements/pricing/Lower.md) · [固定划分](supplements/pricing/Nine.md)

~~~sh
python3 -B models.py price7 --labels 5 --write 1 --menu joint --period full
python3 -B models.py price7 --labels 5 --write 1 --menu single --period 4
python3 -B models.py limit7 --labels 6 --beta 3/4
python3 -B models.py tree9 --labels "$(python3 -c 'print("0123"*128)')"
~~~

**price7(labels=5,write="1",menu="single",period=1)**　至少四个标签。读取一位收费 1，改换标签收非负的 write。single 是不关或单关，joint 是 104 种非临界冲击。时钟周期取正整数或字符串 full，1 表示无钟。price 返回精确分数字符串。五标签长周期的动态规划可能较慢。

**limit7(labels=6,beta="3/4")**　无时钟，单点与联合菜单同解。硬性规定最坏平均改写率不超过非负的 beta。返回最优读率 reads 及 [周期参数](supplements/pricing/Lower.md) cycle。四标签上限小于一时不可行，reads 为空。

**tree9(labels)**　依次输入第 0 到 511 个输入的摘要，标签为 0 到 3。Python 接口接受整数列表或元组，命令行用连续的 512 个数字。masks 列出该划分允许在线自适应三读精确回答的所有奇偶掩码。basis 返回同时覆盖这些请求的线性基，找不到则为 null，此时 separation 为 true。

<a id="lifetime"></a>

## R90 · 读取门槛、全程预算与时钟价格

[研究总览](supplements/lifetime/README.md) · [九位覆盖](supplements/lifetime/Core.md) · [全程上限](supplements/lifetime/Budget.md) · [平均费用](supplements/lifetime/Mean.md) · [一般模型](supplements/lifetime/Rate.md)

~~~sh
python3 -B models.py core9 --masks 15,496,126,511
python3 -B models.py lifetime7 --menu single --labels 6
python3 -B models.py lifetime7 --menu joint --labels 5
python3 -B models.py clock10 --horizon 100
python3 -B models.py clock10 --period 6 --labels 3
~~~

**core9(masks)**　掩码为 0 至 511 的整数。先存两项线性奇偶，后知请求，最多读三个原始位。basis 为两行，rows 给出请求所用的已存位掩码 stored_xor 和原始位掩码 read_mask。basis 为空只表示线性方案不存在。pairs 只计重量 4、5 的互补对数。

**lifetime7(menu="single",labels=5)**　无时钟，标签数至少 4。single 允许不关或单关一处，joint 为全部 104 种非临界冲击。cap 是最小统一改写次数上限，无界返回空。worst 为给定最优控制器的一条达到上限的轨道，含初始关停掩码、第零期起每步的冲击、当前显示、预测、改写前后标签。数字 0 为全部位清零，位号从最低位起。对照上一轮 shock7 的 policy_bound 时注意二者采用不同的控制器。

**clock10(horizon=100,period=None,labels=3)**　十状态分离例。正整数 horizon 指累计期数。周期省略时给完整时钟，1 为无时钟。标签数至少 3。numerator 和 denominator 给出最优长期率，bound 是最小统一总上限，无界返回空。policy_cost 是构造在该时长内的最坏实付次数，未声称每个有限时长的精确最优。通用接口见 supplements.lifetime.Rate。

<a id="renewal"></a>

## R89 · 独立位与相关冲击

[研究总览](supplements/renewal/README.md) · [小请求族](supplements/renewal/Few.md) · [刷新定价](supplements/renewal/Renew.md) · [时钟分类](supplements/renewal/Shock.md) · [随机改写](supplements/renewal/Cycles.md)

~~~sh
python3 -B models.py few --masks 7,56,448,511 --bits 2
python3 -B models.py few --masks 7,56,448,511 --bits 2 --budgets 2,2,2,2
python3 -B models.py renewal --n 24 --write 12
python3 -B models.py shock7 --masks 1,4,8 --labels 5
python3 -B models.py shock7 --masks 5 --labels 5
python3 -B models.py shock7 --period 2 --labels 5
~~~

**few(masks,bits=2,budgets=None)**　独立原始位上的奇偶请求用十进制掩码表示，存储上限取 0 至 4 位。省略预算要求请求数至多 bits+2，返回精确最小最坏读数 depth。给出各项预算后只限制不能直接读完的请求数，返回 feasible。可行时 witness 包含存储基 basis，逐请求缓存组合 combine 与补读位置 read_masks。超过定理范围会报错。

**renewal(n=24,write=12)**　三期显示根据首期奇偶性重复第一串或第二串。n 为正整数串长，write 为非负整数写费。one_bit 是最多两标签的最优费用，fixed 与 adaptive 是至少三标签下的固定付费和自适应价格。非线性日志模型另可从 supplements.renewal.Renew 导入 packets。

**shock7(masks=None,labels=4,period=None)**　labels 是标签种类数，至少 4。传入 0 至 127 的掩码列表表示无钟时每期可选其中一种或不冲击。1,4,8 表示可单关 1、3、4 号中的一处，单个 5 表示同时关 1、3 号。rate 为最优长期最坏改写率，minimum_bounded_labels 为全程改写有界所需的最少标签，空值表示不可能。policy_bound 是所给方案的全程改写上界。省略 masks 时允许任意冲击，period 为正整数时钟周期，1 表示无钟，省略表示完整时刻。返回长期最优率的分子与分母。两种调用均预测下一次冲击前的自然显示。另可用 supplements.renewal.Cycles.uniform(masks) 求直接存滞后位、冲击独立等概率时的全程期望。

<a id="refresh"></a>

## R88 · 非线性优势和刷新时机

[定理总览](supplements/frontiers/README.md) · [两位门槛](supplements/frontiers/Two.md) · [独立例](supplements/frontiers/Lift.md) · [刷新公式](supplements/frontiers/Dynamic.md) · [七群体边界](supplements/frontiers/DynamicSeven.md)

~~~sh
python3 -B models.py gap --bits 2
python3 -B models.py gap --bits 3
python3 -B models.py gap --bits 4 --independent
python3 -B models.py refresh --n 24 --rate 2 --write 18 --horizon 25
python3 -B models.py memory7 --period 1 --closed 5 --at 3
python3 -B models.py memory7 --period 8 --closed 5 --at 3
~~~

**分离例**　函数 `gap(bits=2, independent=False)`。返回给定宽度下的一组严格分离实例的独立输入位数、探测数、请求数和两类最优最坏在线读数 online、affine。independent 只用独立原始坐标，已有例子从四位起。默认相关探测，二位和三位以上使用不同构造。换位数可能换实例，不适合相邻两行相减。固定系统的逐位曲线用下方 multibit。

**动态定价**　函数 `refresh(n=24, rate=2, write=18, horizon=25, extra=0, bits=1)`。n 为正整数核心宽度，rate 是每期新增的可独立查询变化量个数，范围 0 到 n，按环依次更新。write 是每次写费用，horizon 是从零期开始的期数，至少 1。extra 是每期独立新鲜任务的最坏读取，bits 为存储上限，均取非负整数。baseline、cost、saved 分别为无缓存、最优总费和净省，writes 是最少写入的最优固定计划所需次数。先按 short 长度排 short_count 段，再按 long 长度排 long_count 段，从时刻 0 开始在每段起点的期末写入。无写入就忽略段长。useful_age 是单笔写入仍能减少读取的最后年龄，threshold_finite 和 threshold 分别表示当期时域和长期下无需写入的费用门槛。null 门槛表示无上限。period 是最短长期最优周期，静态只需写一次或不写时取 null。非平稳输入另见 `supplements.frontiers.Dynamic.irregular`。

**七群体**　函数 `memory7(period=None, closed=None, at=0)`。period 是正整数时钟周期，1 为无时钟，省略时为完整时钟。输出静态记录的最小标签数与位数（无解时 null）、两位静态编码的最少初始探测（不可行时 null）和两位时的最小最坏后续改写次数。可用 closed 指定初始关闭群体（1 至 7，至多两个），空列表表示全开，命令行用 0 表示全开。at 为当前时刻。程序用确定的两位策略按可见数据计算下一物理状态和新标签。给定时刻用于定位本次回放，策略只能看许可的相位。上面最后两例中，时刻 3 都预测下一步全开，无时钟策略按表把标签 2 改成 3，模 8 方案保持 3。

<a id="exchange"></a>

## R87 · 存一位、发一位、预读一次，各能少算多少？

[四种接口、参数和返回值](supplements/exchange/Interface.md) · [交换定理](supplements/exchange/README.md) · [七群体证书](supplements/exchange/Network.md)

~~~sh
python3 -B models.py reuse --core 60 --counts 1,1,1,1,1,1,1,1 --bits 1 --prep 59
python3 -B models.py exchange --ranks 8 --inputs 45 --bits 9
python3 -B models.py forecast7 --before 3 --bits 1 --closed 1,2
python3 -B models.py multibit --k 7 --bits 5
~~~

前三例分别给出独立调用净省 413 门、九顶点图至少 36 个发送门、七群体预读三次再存一位后最坏还需三读。前两例分别计入预处理或免费解码，第三例只计探测次数。第四例为[36 项重叠请求](supplements/exchange/Multibit.md)，五位任意摘要的最优深度为 2，五位仿射摘要为 3。预读制备费另列。

<a id="joint"></a>

## R86 · 有限测点下，算完再发还是直接传？

[统一定理](supplements/unified/Theorem.md) · [七群体规则与电路编码](supplements/unified/Network.md) · [全部 61 个资源点](supplements/unified/frontier.json)

~~~sh
python3 -B models.py joint --q 3 --g 1 --b 2 --m 4 --error 6 --gate 1/4 --bit 1/3
python3 -B models.py joint --q 3 --g 1 --b 2 --m 4 --error 6 --gate 1/3 --bit 1/3
~~~

两次的最低最坏保证费分别为 18 和 22。Python 接口为 models.joint_rescue，参数同命令行。q 是时零固定测点上限，g 是发送端二输入门上限，b 是定长码宽上限，m 是非空消息组上限。依次默认 3、3、3、7，均可降至 0。q、b 至多 3。error 是原始最低费报价的绝对容差，默认 6。start、read、gate、bit 分别为基础、每处读取、每门计算、每位传输耗时，非负，默认为零。串行计时，网络一直演化，整步时刻先更新，不能利用沉默。接收后允许等待和指定开环救援。此任务与下一个精确报价接口的观测条件不同。

返回最优方案，内含实际资源、报价、动作和保底费用。elapsed 为收信耗时，extra_wait 为需再等的整步数。门的查表顺序和关闭位编码见上文链接。无方案时返回 None，命令行输出 null。其他独立模型可用[通用有限求解器](supplements/unified/finite86.py)或[分块模型接口](supplements/unified/blocks86.py)。

<a id="serial"></a>

## R84 · 报准初始费用后还救得回来吗？

[七群体模型与费用阶梯](supplements/frontier/Network.md) · [共同策略判据](supplements/frontier/Theorem.md) · [复算](supplements/frontier/replay.log)

~~~sh
python3 -B models.py serial --mode prefix --latency 1/3
python3 -B models.py serial --mode fixed --latency 1/3 --start 1/2
python3 -B models.py serial --mode probe --latency 1/3
~~~

函数 `serial_rescue(mode, latency, start=0)`。初始至多两组失活，时零存档。先等 `start` 步再传输，每位用时 `latency`，均接受非负整数、分数或十进制字符串。收齐时若恰逢整数，先更新。可选定长 `fixed`、变长前缀 `prefix` 和自适应读取时零存档的物理位 `probe`。不使用第 15 篇接口的共同输入简化。

返回 `cost` 为最小最坏救援费，无解时为 `null`。每个叶列出码字、探测位顺序、已过整步数、必须准确报告的初态全知最低费、各情形的失活群体编号、实际救援费和动作序列。失活组号连写，减号表示无失活。动作 0 表示空等，1 至 7 分别保护对应群体。在每位用时 1/3、额外时间为零时，三种模式按定长、前缀、探测顺序分别给出 24、18、20。

<a id="direction"></a>

## R83 · 不同初态能否共用同一方向？

[三维几何与动力学](supplements/direction/Dynamics.md) · [可复算的相关误差实例](supplements/direction/Correlation.md) · [有限集合求解器](supplements/direction/solver.py)

~~~sh
python3 -B models.py direction --budget 8 --state 1,0,0,-0.0004,-0.01 --state 0,1,0,0,0 --state 0,0,1,0.00032,0.008 --window
~~~

函数 `three_direction(rows, budget=8, wait=0, window=False)`。每一行输入一个真实可取的情景 `(ax,ay,az,delta,nu)`。三个轴分量组成非零向量，自动归一化。后两项是指定初态的位置和速度偏差，允许区间分别是 ±0.0004、±0.01。使用整数、有理数或十进制字符串。未知绕轴转角取全部可能值。指令限一次，朝向任意。负分量开头请用 `--state=-1,0,0,0,0`。给出的例子刚好是第 83 轮相关区域的三个最坏角点，普通采样点集只保障列出的情景。

- `wait` 用模型时间，`min_cost` 是该时刻的最低整数档，`within_budget` 表示是否可负担。若未决，保留 `null`。设备永远不超过 8 档。
- `checks` 按档位返回判定。可行时把 `normalize_this_vector` 中的精确有理向量归一化得到指令。`unit_display` 仅为近似展示。`active` 是从 1 开始的输入编号，`weights` 是证明所用的凸组合权重。输出可能较长。
- `--window` 额外在预算上限内二分最晚日期。区间左端可行、右端失败，从时零计算。至多二分 19 次，遇到误差边界会保留较宽区间。有限输入的算法枚举至多四点的子集，适合小型反例和已证明的角点归约。

<a id="three-body"></a>

## R82 · 初态有误差，最晚什么时候行动？

[模型与误差证明](supplements/uncertainty/README.md) · [读数的价值](supplements/uncertainty/Sensing.md) · [时间边界](supplements/uncertainty/Segments.md)

~~~sh
python3 -B models.py three-body --budget 8
python3 -B models.py three-body --position 0 --velocity 0 --wait 1/128
~~~

函数 `three_body(budget=8, position=None, velocity=None, wait=0)` 固定第 82 轮的初值族和执行器，按已知朝向、时零采样、单次正向干预计算。位置和径向速度输入为相对中心的偏差读数，误差分别为 ±0.00002 和 ±0.001。省略表示不读。预算为非负整数，等待时间在 0 到 1/64 之间。函数参数用整数、分数或十进制字符串，命令行负分数如 `--velocity=-1/1000`。

输出给出相容范围、在所选时刻的最低档位 `min_cost` 和预算是否足够 `feasible_at_wait`。即使预算不足也列出设备能实现的最低费。`deadline_interval` 以时零为原点，给出该预算下最晚日期的分数包围，左端可行、右端失败。若时零已经失败或未决，参照 `feasible_at_zero`。时间不落在步进网格时，两侧分别验证。`cost_status` 为 `exact`、`infeasible` 或 `unresolved`，后两者分别表示无解和精度不足。未决不判为失败。

## 17 · 再多测一位能降低错判率吗？

[原文第 1 节](17-split/paper.pdf) 假设初值在半开区间 [0,1) 上均匀分布。逐个读取四进制数字，先遇到 0 从 A 口退出，先遇到 3 从 B 口退出。观测量为初值无噪声、从最高位开始的前 `bits` 个二进制位，允许零位。两类错判代价相同。

```sh
python3 models.py exit 6
```

最小平均错判率为 1/16。第 7 位使其降到 1/32，第 8 位保持 1/32。输出 `min_error` 为精确分数字符串，分母指数超过 256 时改用幂式。`log2_min_error` 始终是精确整数。`next_bit_halves_error` 表示再读一位是否减半。含噪声或错位的测量格超出此接口范围。

## 28 · 预报整个时间窗最少需要多少位？

[原文第 1 节](28-coupled/paper.pdf) 使用特定的三次、五次切比雪夫耦合更新，所有变量同步演化。发送方已知整个初态，一次发送定长消息。初态覆盖整个立方体，每一帧、每一实分量均受同一绝对误差上限约束。帧数 `reports` 是正整数，包含第 0 帧。

```sh
python3 models.py coupled 1001 1/8 \
  --channel 4/29,1/64,1/48 --channel 4/29,1/64,1/48 \
  --channel 32/253,1/512,1/48
```

每个 `--channel` 依次给出正尺度 λ、读数中共享变量的系数 β 和反馈权重 b。读数为 λ(xᵢ+βv)，所有 |b| 之和至多 1/4。使用整数、分数或十进制字符串，导入时也可用 `Fraction`。不接受浮点数。

设 u 为正容差除以该路 λ，a 为 |β|。接口逐路判定以下条件。

| u 的范围 | 返回的 block | 该路费用 |
|---|---:|---|
| 57/64 + a ≤ u < 15/16 − a | 2 | 每 2 帧一位 |
| 505/512 + a ≤ u < 127/128 − a | 3 | 每 3 帧一位 |
| u ≥ 1 + a | null | 恒报零，零位 |

最后一组即使不足整组也占一位。例中各路依次为 501、501、334 位，总数 `min_bits` 为 **1,336 位**。若任一路落在未覆盖区间，程序会指出该路，不推断区间外的最优值。

## 15 · 何时失去恢复机会，预算允许等多久？

[原文第 1–3 节](15-intervention/paper.pdf) 要求所有站点使用同一加权输入，计入自身，且无后续冲击。每一步先同步做阈值更新，再将至多 `cap` 个站点设为开。时间 0 在首次更新之前。

```sh
python3 models.py recovery \
  --base 1,200000,200000 --base 3,200000,200000 \
  --extra 600000 --active-extra 500000 \
  --loss 100 --cap 250 --budget 80000000 --observe 100
```

- 每个 `--base` 是基础站点的正整数权重、正整数总数、初始开启数。至少一组。基础站点总权重为 A，基础阈值 m = A + loss，保护单价可取任意正整数，最优方案中无需保护基础站点。
- 另有 `extra` 个权重为 1 的站点，其中 `active-extra` 个已开。总权重 N = A + extra。第 j 个额外站点从 1 编号，阈值为 min(N, N + loss + 1 − j)，保护单价为 2j − 1。
- 计数和预算均为非负整数，开启数不超过对应总数。要求 1 ≤ loss < cap ≤ extra，最重的 cap 个站点总权重严格小于 m。

例中被动演化到 **时刻 5,000** 首次不可恢复，立即干预的最低总费用为 **40,000,000**。预算 80,000,000 允许完整等待 **1,000 步**，再在第 1,001 次自然更新后首次保护。立即启动和等到最后的方案分别在 `plan_now`、`plan_after_wait` 中。按 `runs` 的顺序，每段连续执行 `steps` 步，每一步保护编号 1 到 `protect_first` 的额外站点。

`loss_date` 给出无限预算下被动演化首次失去恢复机会的时刻。初态已不可恢复时为 0，`plan_now` 为空。初态已全开时该日期为空、费用为 0。预算连立即启动也不够，或无需启动时，`latest_waits` 和等待方案均为空。可等 0 步表示必须立即行动。

另一个独立实验让固定站点从第 1 步到第 `observe` 步逐次被动读数。该参数为正整数，默认为 1。`min_fixed_stations` 是可区分全部初始预测类别的最少固定站点数，例中为 6,000。等待采样可能使系统错过恢复时限。

## 在 Python 中调用

```python
from models import aligned_exit, coupled_bits, threshold_recovery

assert aligned_exit(bits=6)["min_error"] == "1/16"
channels = [("4/29", "1/64", "1/48")] * 2 + [("32/253", "1/512", "1/48")]
assert coupled_bits(reports=1001, tolerance="1/8", channels=channels)["min_bits"] == 1336
plan = threshold_recovery(
    base=[(1, 200000, 200000), (3, 200000, 200000)],
    extra=600000, active_extra=500000, loss=100, cap=250,
    budget=80000000, observe=100,
)
assert plan["latest_waits"] == 1000
```

[测试](test_models.py) 直接运行[第 15 篇的原核验脚本](15-intervention/check.py)，再用其费用和站点数函数逐项交叉核对。测试还检查容差端点、不可恢复、预算不足及各篇给出的数值例。一般结论的证明见各文。
