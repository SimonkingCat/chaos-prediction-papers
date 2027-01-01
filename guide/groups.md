# 群体与观测名单

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**只看哪些群体，能预测多远？** 知道总票数时选人看 14。只有历次多数方向时看 38。判断名单能否覆盖未来时刻看 40。

输入包括已知宏观量、微观更新机制、可读成员与目标时间。

结果包括最低读取数、候选名单、所需历史长度或概率误差。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [14 · 知道总数后还需要观察谁](../14-identities/paper.pdf) | 给出双线性反馈中随预算改变的名单排序与自适应下界。 | [说明](../14-identities/README.md) · [源码](../14-identities/paper.tex) · [程序](../14-identities/check.py) · [记录](../14-identities/verification.log) |
| [38 · 从多数历史预报未来方向和首次转向](../38-history/paper.pdf) | 九人模型记录八次多数方向后，查五个位置、用十二种消息，能把两类概率误差控制在 0.01。 | [说明](../38-history/README.md) · [源码](../38-history/paper.tex) · [程序](../38-history/check.py) · [记录](../38-history/verification.log) |
| [40 · 一张观测名单要检验到未来第几步](../40-horizons/paper.pdf) | 由最小冲突集合首次出现的时间确定检验长度。五人模型可在前三步都通过，第四步才失效。 | [说明](../40-horizons/README.md) · [源码](../40-horizons/paper.tex) · [程序](../40-horizons/check.py) · [记录](../40-horizons/verification.log) |
| [08 · 相同局部统计下的群体预测](../08-scaling/paper.pdf) | 任意 512 人的一步联合分布相同，仍可能相差 513 次初态读取。 | [说明](../08-scaling/README.md) · [源码](../08-scaling/paper.tex) · [程序](../08-scaling/check.py) · [记录](../08-scaling/verification.log) |
| [39 · 非线性反馈下等待多久才能免读](../39-critical/paper.pdf) | 条件独立更新下，三次、五次、七次反馈在临界带内的免读等待指数分别为 1/2、2/3、3/4。 | [说明](../39-critical/README.md) · [源码](../39-critical/paper.tex) · [程序](../39-critical/check.py) · [记录](../39-critical/verification.log) |

[第 92 轮 · 十二项非线性判定、一般系统读写价格与时钟](../supplements/exchange92/README.md) · [复算记录](../supplements/exchange92/replay.log)

[第 91 轮 · 同轨道读写价格、时钟与九位三读门槛](../supplements/pricing/README.md) · [复算记录](../supplements/pricing/replay.log)

[第 90 轮 · 非线性摘要的读取门槛与全程改写预算](../supplements/lifetime/README.md) · [复算记录](../supplements/lifetime/replay.log)

[第 89 轮 · 独立原始位的限制与相关冲击下的刷新](../supplements/renewal/README.md) · [复算记录](../supplements/renewal/replay.log)

[第 88 轮 · 非线性摘要的最小宽度与信息寿命](../supplements/frontiers/README.md) · [复算记录](../supplements/frontiers/replay.log)

[第 87 轮 · 信息与计算的交换关系](../supplements/exchange/README.md) · [复算记录](../supplements/exchange/replay.log)

[第 86 轮 · 预测、计算与干预的统一框架](../supplements/unified/README.md) · [复算记录](../supplements/unified/replay.log)

[第 81 轮 · 预测精度、不可逆与最低干预费，三体解析应用](../supplements/decision/README.md) · [复算记录](../supplements/replay.log)

## 使用边界

概率估计误差和事件命中率分开使用。条件独立与允许相关的结果也要分开。

## 可以接着问

如果读数有时间延迟，原本足够的名单何时会失效？

相关分支　[不可逆与干预](action.md) · [通信、记忆与计算](memory.md)

导出本分支　`python3 papers.py groups --json`
