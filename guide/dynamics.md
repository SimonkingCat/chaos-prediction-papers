# 扰动、反馈与临界点

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**预报误差何时会越过容许范围？** 先看 06 的瞬态峰值，再用 42 判断多个区间极值能否由同一段历史达到。热环的两个耦合模型见 36、37。

输入包括更新方程、扰动范围、耦合方向、预测时窗和安全阈值。

结果包括逐时误差半径、极值能否达到、临界反馈或精度尺度。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [06 · 持续扰动下的最优预测半径](../06-cascade/paper.pdf) | 最坏时刻可能早于稳态。用定精度外包计算全期误差。 | [说明](../06-cascade/README.md) · [源码](../06-cascade/paper.tex) · [程序](../06-cascade/check.py) · [记录](../06-cascade/verification.log) |
| [07 · 长期预报的两条临界线](../07-feedback/paper.pdf) | 区分最坏情况下可能转向与整段未来达到 99% 覆盖的门槛。 | [说明](../07-feedback/README.md) · [源码](../07-feedback/paper.tex) · [程序](../07-feedback/check.py) · [记录](../07-feedback/verification.log) |
| [42 · 耦合反馈的区间边界能否真正达到](../42-paths/paper.pdf) | 追踪同一个输入的正负路径，判断区间上下界能否由一条相容历史实现。 | [说明](../42-paths/README.md) · [源码](../42-paths/paper.tex) · [程序](../42-paths/check.py) · [记录](../42-paths/verification.log) |
| [30 · 预测精度何时不服从幂律](../30-nonpower/paper.pdf) | 两个多项式系统分别给出比任何正幂都慢的误差衰减，以及随噪声尺度振荡的误差指数。 | [说明](../30-nonpower/README.md) · [源码](../30-nonpower/paper.tex) · [程序](../30-nonpower/check.py) · [记录](../30-nonpower/verification.log) |
| [36 · 热传导叠加混沌读数的三种成本](../36-heat/paper.pdf) | 对扩散时间尺度的指定热环，容差与混沌振幅相等时出现介于两侧的临界增长律。 | [说明](../36-heat/README.md) · [源码](../36-heat/paper.tex) · [程序](../36-heat/check.py) · [记录](../36-heat/verification.log) |
| [37 · 微弱双向反馈怎样改变预报成本](../37-flux/paper.pdf) | 比较两种守恒耦合。即使温度变化一致很小，指定源项也能使长期每步通信成本严格为正。 | [说明](../37-flux/README.md) · [源码](../37-flux/paper.tex) · [程序](../37-flux/check.py) · [记录](../37-flux/verification.log) |

[第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](../supplements/horizon/README.md) · [复算记录](../supplements/horizon/replay.log)

[第 92 轮 · 十二项非线性判定、一般系统读写价格与时钟](../supplements/exchange92/README.md) · [复算记录](../supplements/exchange92/replay.log)

[第 91 轮 · 同轨道读写价格、时钟与九位三读门槛](../supplements/pricing/README.md) · [复算记录](../supplements/pricing/replay.log)

[第 90 轮 · 非线性摘要的读取门槛与全程改写预算](../supplements/lifetime/README.md) · [复算记录](../supplements/lifetime/replay.log)

[第 89 轮 · 独立原始位的限制与相关冲击下的刷新](../supplements/renewal/README.md) · [复算记录](../supplements/renewal/replay.log)

## 使用边界

误差超标、自然轨道转向和失去恢复能力是不同事件。判断恢复能力还需要可用动作及预算。

## 可以接着问

守恒反馈的正速率区间与充分上界之间，精确临界点在哪里？

相关分支　[不可逆与干预](action.md) · [双出口与噪声](risk.md)

导出本分支　`python3 papers.py dynamics --json`
