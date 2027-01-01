# 双出口与噪声

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**多读一位，能少错多少？** 先用 17 算平分刻度的收益，再看 02 和 03 中固定物理噪声时的极限。

输入包括出口规则、初值分布、测量噪声、刻度与判决方式。

结果包括最小错判率、细分收益或预测风险界。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [17 · 双出口预测中多测一位何时有用](../17-split/paper.pdf) | 在指定含噪父格内，刻度平移超过半个细格后，再细分才会降低错判率。 | [说明](../17-split/README.md) · [源码](../17-split/paper.tex) · [程序](../17-split/check.py) · [记录](../17-split/verification.log) |
| [02 · 双出口系统的最小错判率](../02-exit/paper.pdf) | 单次均匀噪声下，误差按半宽的平方根变化，归一化系数持续振荡。 | [说明](../02-exit/README.md) · [源码](../02-exit/paper.tex) · [程序](../02-exit/check.py) · [记录](../02-exit/verification.log) |
| [03 · 哪些噪声让细分刻度仍然有用](../03-digits/paper.pdf) | 用四进制位判断特殊噪声下，继续细分刻度能减少多少错判。 | [说明](../03-digits/README.md) · [源码](../03-digits/paper.tex) · [程序](../03-digits/check.py) · [记录](../03-digits/verification.log) |
| [04 · 用三项谱熵估计观测收益](../04-entropy/paper.pdf) | 比较一般概率表与双出口模型中，有限精度如何限制收益估计。 | [说明](../04-entropy/README.md) · [源码](../04-entropy/paper.tex) · [程序](../04-entropy/check.py) · [记录](../04-entropy/verification.log) |
| [05 · 从相邻初态的分歧估计预测风险](../05-modulus/paper.pdf) | 给出单次带噪观测的双侧界，并计算多状态退出系统的对数修正。 | [说明](../05-modulus/README.md) · [源码](../05-modulus/paper.tex) · [程序](../05-modulus/check.py) · [记录](../05-modulus/verification.log) |

[第 85 轮 · 整球变长编码与共边约束](../supplements/mixed/README.md) · [复算记录](../supplements/mixed/replay.log)

[第 84 轮 · 变长消息、计算时延与不可逆成本](../supplements/frontier/README.md) · [复算记录](../supplements/frontier/replay.log)

[第 83 轮 · 三体方向误差、最少消息与行动期限](../supplements/direction/README.md) · [复算记录](../supplements/direction/replay.log)

[第 82 轮 · 初态有误差，最晚何时干预](../supplements/uncertainty/README.md) · [复算记录](../supplements/uncertainty/replay.log)

[可直接运行的模型与示例](../MODELS.md)

## 使用边界

对齐与平移、固定噪声与随格宽缩放的噪声，适用的公式不同。

## 可以接着问

换一个噪声分布后，能否仍用局部判据识别无效的刻度细分？

相关分支　[观测与三体](observe.md) · [群体与观测名单](groups.md)

导出本分支　`python3 papers.py risk --json`
