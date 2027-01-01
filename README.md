# Chaos, prediction and intervention

**SimonkingCat · 1 January 2027 · Research manuscripts · Volumes I & II**

[第二册 · 新增 29 篇 · 126 页](Chaos-Papers-v2.pdf)　｜　[第一册 · 原 16 篇 · 79 页](Chaos-Papers-v1.pdf)　｜　[收录范围、证据与勘误](REVIEW.md)

**共 45 篇。** 两册 PDF 都有可跳转的中文目录。第二册的题目编号为 17–45。各目录内提供英文论文、LaTeX 源码、运行记录，以及独立复核所需的程序和数据。

Forty-five AI-assisted manuscripts with individual PDFs, LaTeX sources and executable checks. These are research drafts, without a claim of peer review or a priority determination. The exchange construction in Paper 01 requires an equal mass pair. The continuous-offset coding optimum in Paper 09 remains open. The 23-read lower bound in Paper 12 assumes endpoint queries.

代码只复核各文中指定的计算及有限命题。一般性数学结论以书面证明为准。系列中的“信息”分别可能指读数次数、消息位数或连续状态维数。跨论文比较时应先核对测量规则、目标和损失函数。

## 第二册 · Volume II

### 17–23　观测窗口、三体与状态维数

| 编号 | 论文 | 关键结论与条件 | 附件 |
|---:|---|---|---|
| 17 | [双出口预测中多测一位何时有用](17-split/paper.pdf) | 在指定含噪父格内，刻度平移超过半个细格后，再细分才会降低错判率。 | [方法与核验](17-split/README.md) · [源码](17-split/paper.tex) |
| 18 | [短观测窗会把误差放大多少](18-jets/paper.pdf) | 用有限阶输出导数区分最坏放大与小误差放大。指数相同，固定误差下的表现仍可能不同。 | [方法与核验](18-jets/README.md) · [源码](18-jets/paper.tex) |
| 19 | [三体预测最少还要加几个读数](19-sensors/paper.pdf) | 在指定空间三体模型里，要把短时误差放大控制为常数量级，允许共线时须加七个标量。 | [方法与核验](19-sensors/README.md) · [源码](19-sensors/paper.tex) |
| 20 | [多项式动力学的观测窗口](20-visibility/paper.pdf) | 一般微分秩与全域可区分性需要不同的检查长度。用双状态多项式理想核对后者。 | [方法与核验](20-visibility/README.md) · [源码](20-visibility/paper.tex) |
| 21 | [解码光滑性与最低预测维数](21-regularity/paper.pdf) | 带符号尺度的幂次观测中，要求解码器可微可能比只要求连续多用一个实坐标。 | [方法与核验](21-regularity/README.md) · [源码](21-regularity/paper.tex) |
| 22 | [读数相同，最小同步维数却不同](22-synchrony/paper.pdf) | 两套光滑系统给出相同的未来读数。要求每步重新编码一致时，一套需一维，另一套需二维。 | [方法与核验](22-synchrony/README.md) · [源码](22-synchrony/paper.tex) |
| 23 | [自动筛选不受未知输入影响的宏观量](23-protected/paper.pdf) | 给出固定多项式字典上的终止算法，并说明何时能用额外证书覆盖任意次数。 | [方法与核验](23-protected/README.md) · [源码](23-protected/paper.tex) |

### 24–30　运行记忆和长期预测成本

| 编号 | 论文 | 关键结论与条件 | 附件 |
|---:|---|---|---|
| 24 | [初始通信和运行记忆的精确交换](24-rotation/paper.pdf) | 百万次无时钟相位预报中，初始消息从 3 位增至 4 位，最少运行记忆从 23 位降至 13 位。 | [方法与核验](24-rotation/README.md) · [源码](24-rotation/paper.tex) |
| 25 | [混沌读数的三种记忆增长规律](25-fibonacci/paper.pdf) | 只改变观测权重，所需状态数就能恒为一、线性增长，或精确等于斐波那契数。 | [方法与核验](25-fibonacci/README.md) · [源码](25-fibonacci/paper.tex) |
| 26 | [预报本身必须是合法轨道的代价](26-fold/paper.pdf) | 只观察圆周平方映射的实部。在给定粗容差区间内，要求预报遵循原方程会提高长期成本。 | [方法与核验](26-fold/README.md) · [源码](26-fold/paper.tex) |
| 27 | [环面预报的增长率和精度成本](27-torus/paper.pdf) | 有限步可恢复观测频率时，消息长度由扩张、单位模约旦块和精度共同决定。 | [方法与核验](27-torus/README.md) · [源码](27-torus/paper.tex) |
| 28 | [提前知道局部放大最快的变量能省多少位](28-coupled/paper.pdf) | 四维反馈例预报 1,001 帧恰需 1,336 位。在指定容差下，免费告知该变量初值也不省位。 | [方法与核验](28-coupled/README.md) · [源码](28-coupled/paper.tex) |
| 29 | [一维可见流的两种长期成本](29-lineflow/paper.pdf) | 固定误差时，所需位数有界或随时长按对数增长。临界误差需检验端点附近的单侧读数。 | [方法与核验](29-lineflow/README.md) · [源码](29-lineflow/paper.tex) |
| 30 | [预测精度何时不服从幂律](30-nonpower/paper.pdf) | 两个多项式系统分别给出比任何正幂都慢的误差衰减，以及随噪声尺度振荡的误差指数。 | [方法与核验](30-nonpower/README.md) · [源码](30-nonpower/paper.tex) |

### 31–37　共同偏移、环形系统与热传导

| 编号 | 论文 | 关键结论与条件 | 附件 |
|---:|---|---|---|
| 31 | [连续偏移下的八步预测](31-continuous/paper.pdf) | 误差为一半时至少需 2,959 行，7,337 行足够。12 位是否够用仍待判定。 | [方法与核验](31-continuous/README.md) · [源码](31-continuous/paper.tex) |
| 32 | [公共偏移让长期预测多花多少位](32-levels/paper.pdf) | 连续偏移多花约两倍时长的二进制对数位。近最优表中有固定比例的行需用到第三个值。 | [方法与核验](32-levels/README.md) · [源码](32-levels/paper.tex) |
| 33 | [容差变化时的无穷多个速率平台](33-plateaux/paper.pdf) | 误差略低于一半时，每步位数在无穷多个区间内恒定。误差 0.455 对应每步约 1.14115 位。 | [方法与核验](33-plateaux/README.md) · [源码](33-plateaux/paper.tex) |
| 34 | [用一条消息预测一亿格环的全部未来均值](34-trajectory/paper.pdf) | 两条指定规则下，任意正整数时刻的均值误差不超过 0.01，至少需要 84 位，399 位足够。 | [方法与核验](34-trajectory/README.md) · [源码](34-trajectory/paper.tex) |
| 35 | [末三次同时选址时的通信门槛](35-batch/paper.pdf) | 前 20 次按规定从两端读取，末 3 次同时选址。两类各命中至少 1% 的共享码表恰需 12 位。 | [方法与核验](35-batch/README.md) · [源码](35-batch/paper.tex) |
| 36 | [热传导叠加混沌读数的三种成本](36-heat/paper.pdf) | 对扩散时间尺度的指定热环，容差与混沌振幅相等时出现介于两侧的临界增长律。 | [方法与核验](36-heat/README.md) · [源码](36-heat/paper.tex) |
| 37 | [微弱双向反馈怎样改变预报成本](37-flux/paper.pdf) | 比较两种守恒耦合。即使温度变化一致很小，指定源项也能使长期每步通信成本严格为正。 | [方法与核验](37-flux/README.md) · [源码](37-flux/paper.tex) |

### 38–45　群体预报、计算和干预

| 编号 | 论文 | 关键结论与条件 | 附件 |
|---:|---|---|---|
| 38 | [从多数历史预报未来方向和首次转向](38-history/paper.pdf) | 九人模型记录八次多数方向后，查五个位置、用十二种消息，能把两类概率误差控制在 0.01。 | [方法与核验](38-history/README.md) · [源码](38-history/paper.tex) |
| 39 | [非线性反馈下等待多久才能免读](39-critical/paper.pdf) | 条件独立更新下，三次、五次、七次反馈在临界带内的免读等待指数分别为 1/2、2/3、3/4。 | [方法与核验](39-critical/README.md) · [源码](39-critical/paper.tex) |
| 40 | [一张观测名单要检验到未来第几步](40-horizons/paper.pdf) | 由最小冲突集合首次出现的时间确定检验长度。五人模型可在前三步都通过，第四步才失效。 | [方法与核验](40-horizons/README.md) · [源码](40-horizons/paper.tex) |
| 41 | [同样只发一位，编码计算量为什么不同](41-gatecost/paper.pdf) | 允许任意二输入布尔门时，指定任务的一位预报误差在第 n+1 门从 3/8 降至 3/16。 | [方法与核验](41-gatecost/README.md) · [源码](41-gatecost/paper.tex) |
| 42 | [耦合反馈的区间边界能否真正达到](42-paths/paper.pdf) | 追踪同一个输入的正负路径，判断区间上下界能否由一条相容历史实现。 | [方法与核验](42-paths/README.md) · [源码](42-paths/paper.tex) |
| 43 | [异质平滑反馈的恢复阈值和最少读数](43-signals/paper.pdf) | 反推预算阈值计算最小恢复费用。单个探头能区分校准集，未必能判定全域出口。 | [方法与核验](43-signals/README.md) · [源码](43-signals/paper.tex) |
| 44 | [传输滞后何时反而有利于恢复](44-lag/paper.pdf) | 七群体反例中，增加滞后能挽救原先无法恢复的全零态。另核对最少测点和整数读数量程。 | [方法与核验](44-lag/README.md) · [源码](44-lag/paper.tex) |
| 45 | [反复冲击下持续保护需要多少钱](45-guard/paper.pdf) | 在指定七群体模型中，核验 56 种容量和观测预算组合，给出非负读数价格下的最优长期费用。 | [方法与核验](45-guard/README.md) · [源码](45-guard/paper.tex) |

## 第一册 · Volume I

| 编号 | 论文 | 关键结论与条件 | 附件 |
|---:|---|---|---|
| 01 | [三体互距要测多少次](01-three-body/paper.pdf) | 平面四帧、空间六帧足够。增加指定潮汐标量后，空间三帧恰好。 | [方法与核验](01-three-body/README.md) · [源码](01-three-body/paper.tex) |
| 02 | [双出口系统的最小错判率](02-exit/paper.pdf) | 单次均匀噪声下，误差按半宽的平方根变化，归一化系数持续振荡。 | [方法与核验](02-exit/README.md) · [源码](02-exit/paper.tex) |
| 03 | [哪些噪声让细分刻度仍然有用](03-digits/paper.pdf) | 用四进制位判断特殊噪声下，继续细分刻度能减少多少错判。 | [方法与核验](03-digits/README.md) · [源码](03-digits/paper.tex) |
| 04 | [用三项谱熵估计观测收益](04-entropy/paper.pdf) | 比较一般概率表与双出口模型中，有限精度如何限制收益估计。 | [方法与核验](04-entropy/README.md) · [源码](04-entropy/paper.tex) |
| 05 | [从相邻初态的分歧估计预测风险](05-modulus/paper.pdf) | 给出单次带噪观测的双侧界，并计算多状态退出系统的对数修正。 | [方法与核验](05-modulus/README.md) · [源码](05-modulus/paper.tex) |
| 06 | [持续扰动下的最优预测半径](06-cascade/paper.pdf) | 最坏时刻可能早于稳态。用定精度外包计算全期误差。 | [方法与核验](06-cascade/README.md) · [源码](06-cascade/paper.tex) |
| 07 | [长期预报的两条临界线](07-feedback/paper.pdf) | 区分最坏情况下可能转向与整段未来达到 99% 覆盖的门槛。 | [方法与核验](07-feedback/README.md) · [源码](07-feedback/paper.tex) |
| 08 | [相同局部统计下的群体预测](08-scaling/paper.pdf) | 任意 512 人的一步联合分布相同，仍可能相差 513 次初态读取。 | [方法与核验](08-scaling/README.md) · [源码](08-scaling/paper.tex) |
| 09 | [十一格偏移与八列预测的最少位数](09-coding/paper.pdf) | 固定十一格模型恰需 12 位。连续偏移下的最优位数仍待判定。 | [方法与核验](09-coding/README.md) · [源码](09-coding/paper.tex) |
| 10 | [报告时刻怎样改变通信量](10-ring/paper.pdf) | 一亿格示例中，首帧需 100 个编号，终局需 26 个，合报需 425 个。 | [方法与核验](10-ring/README.md) · [源码](10-ring/paper.tex) |
| 11 | [规则 1665 的有限扰动](11-packets/paper.pdf) | 考察全 2 背景上，有限扰动能否经过若干步平移复现。 | [方法与核验](11-packets/README.md) · [源码](11-packets/paper.tex) |
| 12 | [从两端测量整段轨迹的读数门槛](12-readout/paper.pdf) | 161 格算例中，限定两端读取，两类命中率各达 1% 恰需 23 读。 | [方法与核验](12-readout/README.md) · [源码](12-readout/paper.tex) |
| 13 | [编码计算量与最短消息](13-computation/paper.pdf) | 研究双向约化何时保留整条成本曲线，以及该方法的适用边界。 | [方法与核验](13-computation/README.md) · [源码](13-computation/paper.tex) |
| 14 | [知道总数后还需要观察谁](14-identities/paper.pdf) | 给出双线性反馈中随预算改变的名单排序与自适应下界。 | [方法与核验](14-identities/README.md) · [源码](14-identities/paper.tex) |
| 15 | [失守日期、最晚干预与最低费](15-intervention/paper.pdf) | 共享加权输入的阈值网络中，用两个候选时长求最优费用。 | [方法与核验](15-intervention/README.md) · [源码](15-intervention/paper.tex) |
| 16 | [一边预报，一边干预](16-active/paper.pdf) | 七群体实例中，联合任务从五读增至六读，最坏费用由 30 降至 18。 | [方法与核验](16-active/README.md) · [源码](16-active/paper.tex) |

## Reproducibility

Use Python 3.12 with assertions enabled. Run these commands inside an individual paper directory. For Papers 02–45 run the commands below. Papers 20, 21 and 23 use SymPy 1.14.0. Paper 34 uses NumPy 2.3.5. Paper 35 requires a GNU-compatible C++17 compiler available as `c++` and can take several minutes. The remaining checkers in this range use the Python standard library.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

Paper 01 uses Python 3.12, SymPy 1.14.0 and Lean 4.33.1. Run its verification with the command below. It checks the algebraic components and finite examples specified in the paper. LEAN may be set to the compiler path.

~~~sh
python3 -B verify.py
~~~

The accompanying SHA256SUMS covers every paper, source, input, readme and verification log. Please cite the specific manuscript title, SimonkingCat, volume and manuscript number, 1 January 2027 and the precise assumptions used. Paper 01 credits the OpenAI mathematical manuscripts for the tidal projection idea and derives its own sensor formula.

## Reading guide for Volume I

- Start with 01 for Newtonian three-body range forecasting.
- Read 02–05 for the distinction between noisy prediction, precision of an instrument and the value of refining measurements. Paper 03 addresses the exceptional widths excluded from the generic refinement result in 02.
- Read 06–08 for error propagation, thresholds and dependence among agents.
- Read 09–13 for quantization, cellular automata and the cost of computation.
- Read 14–16 for choosing observations and deciding when to intervene. The seven-site case in 16 uses an independent recovery-only search with no scheduled information disclosure.
