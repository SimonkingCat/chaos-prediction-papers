# 码表与环形系统

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**同一条消息能覆盖多少未来？** 先对照 09 的十一格和 31 的连续偏移，再区分 10 的指定时刻与 34 的所有未来时刻。

输入包括环规则或轨道、允许的偏移、报告时刻、误差及选址协议。

结果包括消息行数、位数上下界、读数门槛或可分离轨道。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [09 · 十一格偏移与八列预测的最少位数](../09-coding/paper.pdf) | 固定十一格模型恰需 12 位。连续偏移下的最优位数仍待判定。 | [说明](../09-coding/README.md) · [源码](../09-coding/paper.tex) · [程序](../09-coding/check.py) · [记录](../09-coding/verification.log) |
| [31 · 连续偏移下的八步预测](../31-continuous/paper.pdf) | 误差为 1/2 时，随文证书给出 2,959 行下界和 7,337 行上界。12 位是否足够仍未判定。 | [说明](../31-continuous/README.md) · [源码](../31-continuous/paper.tex) · [程序](../31-continuous/check.py) · [记录](../31-continuous/verification.log) |
| [32 · 公共偏移让长期预测多花多少位](../32-levels/paper.pdf) | 容差 1/2 且有连续公共偏移时，长度 T 的预报需要 T + 2 log₂ T + O(1) 位。近最优表中有固定比例的行需用到第三个值。 | [说明](../32-levels/README.md) · [源码](../32-levels/paper.tex) · [程序](../32-levels/check.py) · [记录](../32-levels/verification.log) |
| [33 · 容差变化时的无穷多个速率平台](../33-plateaux/paper.pdf) | 误差略低于一半时，每步位数在无穷多个区间内恒定。误差 0.455 对应每步约 1.14115 位。 | [说明](../33-plateaux/README.md) · [源码](../33-plateaux/paper.tex) · [程序](../33-plateaux/check.py) · [记录](../33-plateaux/verification.log) |
| [10 · 报告时刻怎样改变通信量](../10-ring/paper.pdf) | 一亿格示例中，首帧需 100 个编号，终局需 26 个，合报需 425 个。 | [说明](../10-ring/README.md) · [源码](../10-ring/paper.tex) · [程序](../10-ring/check.py) · [记录](../10-ring/verification.log) |
| [34 · 用一条消息预测一亿格环的全部未来均值](../34-trajectory/paper.pdf) | 两条指定规则下，任意正整数时刻的均值误差不超过 0.01，至少需要 84 位，399 位足够。 | [说明](../34-trajectory/README.md) · [源码](../34-trajectory/paper.tex) · [程序](../34-trajectory/check.py) · [记录](../34-trajectory/verification.log) |
| [11 · 规则 1665 的有限扰动](../11-packets/paper.pdf) | 考察全 2 背景上，有限扰动能否经过若干步平移复现。 | [说明](../11-packets/README.md) · [源码](../11-packets/paper.tex) · [程序](../11-packets/check.py) · [记录](../11-packets/verification.log) |
| [12 · 从两端测量整段轨迹的读数门槛](../12-readout/paper.pdf) | 161 格算例中，限定两端读取，两类命中率各达 1% 恰需 23 读。 | [说明](../12-readout/README.md) · [源码](../12-readout/paper.tex) · [程序](../12-readout/check.py) · [记录](../12-readout/verification.log) |
| [35 · 末三次同时选址时的通信门槛](../35-batch/paper.pdf) | 前 20 次按规定从两端读取，末 3 次同时选址。两类各命中至少 1% 的共享码表恰需 12 位。 | [说明](../35-batch/README.md) · [源码](../35-batch/paper.tex) · [程序](../35-batch/check.py) · [记录](../35-batch/verification.log) |

[第 92 轮 · 十二项非线性判定、一般系统读写价格与时钟](../supplements/exchange92/README.md) · [复算记录](../supplements/exchange92/replay.log)

[第 91 轮 · 同轨道读写价格、时钟与九位三读门槛](../supplements/pricing/README.md) · [复算记录](../supplements/pricing/replay.log)

[第 90 轮 · 非线性摘要的读取门槛与全程改写预算](../supplements/lifetime/README.md) · [复算记录](../supplements/lifetime/replay.log)

[第 89 轮 · 独立原始位的限制与相关冲击下的刷新](../supplements/renewal/README.md) · [复算记录](../supplements/renewal/replay.log)

[第 88 轮 · 非线性摘要的最小宽度与信息寿命](../supplements/frontiers/README.md) · [复算记录](../supplements/frontiers/replay.log)

[第 87 轮 · 信息与计算的交换关系](../supplements/exchange/README.md) · [复算记录](../supplements/exchange/replay.log)

[第 86 轮 · 预测、计算与干预的统一框架](../supplements/unified/README.md) · [复算记录](../supplements/unified/replay.log)

## 使用边界

行数换成位数须取二进制对数再向上取整。固定十一格和长期速率都不能代替连续域的八步证明。

## 可以接着问

连续偏移的八步预测在误差 1/2 时，4,096 行是否足够？

相关分支　[通信、记忆与计算](memory.md) · [扰动、反馈与临界点](dynamics.md)

导出本分支　`python3 papers.py coding --json`
