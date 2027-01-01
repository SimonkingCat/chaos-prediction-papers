# Chaos, prediction and intervention

**SimonkingCat · 1 January 2027 · Research manuscripts v1**

[中文可跳转目录与 79 页合订本 · Combined PDF](Chaos-Papers-v1.pdf)

Sixteen AI-assisted manuscripts with individual PDFs, LaTeX sources and executable checks. These are research drafts, without a claim of peer review or a priority determination. The exchange construction in Paper 01 requires an equal mass pair. The continuous-offset coding optimum in Paper 09 remains open. The 23-read lower bound in Paper 12 assumes endpoint queries.

按问题整理的 16 篇混沌与预测研究稿。每篇均有中文导读、英文论文、源文件及核验记录。代码只复核各文中指定的计算及有限命题。一般性数学结论以书面证明为准。系列中的“信息”分别可能指读数次数、消息位数或连续状态维数。跨论文比较时应先核对测量规则、目标和损失函数。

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

Use Python 3.12 with assertions enabled. Run these commands inside an individual paper directory. Papers 02 through 16 use only the Python standard library.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

Paper 01 uses Python 3.12, SymPy 1.14.0 and Lean 4.33.1. Run its verification with the command below. It checks the algebraic components and finite examples specified in the paper. LEAN may be set to the compiler path.

~~~sh
python3 -B verify.py
~~~

The accompanying SHA256SUMS covers every paper, source, input, readme and verification log. Please cite the specific manuscript title, SimonkingCat, v1, 1 January 2027 and the precise assumptions used. Paper 01 credits the OpenAI mathematical manuscripts for the tidal projection idea and derives its own sensor formula.

## Reading guide

- Start with 01 for Newtonian three-body range forecasting.
- Read 02–05 for the distinction between noisy prediction, precision of an instrument and the value of refining measurements. Paper 03 addresses the exceptional widths excluded from the generic refinement result in 02.
- Read 06–08 for error propagation, thresholds and dependence among agents.
- Read 09–13 for quantization, cellular automata and the cost of computation.
- Read 14–16 for choosing observations and deciding when to intervene. The seven-site case in 16 uses an independent recovery-only search with no scheduled information disclosure.
