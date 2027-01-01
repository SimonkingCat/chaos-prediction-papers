# 观测与三体

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**要测什么，至少测几次？** 三体互距的历史帧数看 01。已有三条带标号距离记录，想增加当前读数来降低误差时看 19。

输入包括动力方程、初态范围、传感器、历史窗与目标精度。

结果包括观测帧数、附加标量数、误差放大或状态维数。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [01 · 三体互距要测多少次](../01-three-body/paper.pdf) | 平面四帧、空间六帧足够。增加指定潮汐标量后，空间三帧恰好。 | [说明](../01-three-body/README.md) · [源码](../01-three-body/paper.tex) · [程序](../01-three-body/verify.py) · [记录](../01-three-body/verification.log) |
| [19 · 三体预测最少还要加几个读数](../19-sensors/paper.pdf) | 已有三条带标号距离记录时，要使短时误差放大有常数上界，允许共线须加 7 个标量，满足指定面积余量须加 6 个。 | [说明](../19-sensors/README.md) · [源码](../19-sensors/paper.tex) · [程序](../19-sensors/check.py) · [记录](../19-sensors/verification.log) |
| [18 · 短观测窗会把误差放大多少](../18-jets/paper.pdf) | 用有限阶输出导数区分最坏放大与小误差放大。指数相同，固定误差下的表现仍可能不同。 | [说明](../18-jets/README.md) · [源码](../18-jets/paper.tex) · [程序](../18-jets/check.py) · [记录](../18-jets/verification.log) |
| [20 · 多项式动力学的观测窗口](../20-visibility/paper.pdf) | 一般微分秩与全域可区分性需要不同的检查长度。用双状态多项式理想核对后者。 | [说明](../20-visibility/README.md) · [源码](../20-visibility/paper.tex) · [程序](../20-visibility/check.py) · [记录](../20-visibility/verification.log) |
| [21 · 解码光滑性与最低预测维数](../21-regularity/paper.pdf) | 带符号尺度的幂次观测中，要求解码器可微可能比只要求连续多用一个实坐标。 | [说明](../21-regularity/README.md) · [源码](../21-regularity/paper.tex) · [程序](../21-regularity/check.py) · [记录](../21-regularity/verification.log) |
| [22 · 读数相同，最小同步维数却不同](../22-synchrony/paper.pdf) | 两套光滑系统给出相同的未来读数。要求每步重新编码一致时，一套需一维，另一套需二维。 | [说明](../22-synchrony/README.md) · [源码](../22-synchrony/paper.tex) · [程序](../22-synchrony/check.py) · [记录](../22-synchrony/verification.log) |
| [23 · 自动筛选不受未知输入影响的宏观量](../23-protected/paper.pdf) | 给出固定多项式字典上的终止算法，并说明何时能用额外证书覆盖任意次数。 | [说明](../23-protected/README.md) · [源码](../23-protected/paper.tex) · [程序](../23-protected/check.py) · [记录](../23-protected/verification.log) |

[第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](../supplements/horizon/README.md) · [复算记录](../supplements/horizon/replay.log)

[第 92 轮 · 十二项非线性判定、一般系统读写价格与时钟](../supplements/exchange92/README.md) · [复算记录](../supplements/exchange92/replay.log)

[第 91 轮 · 同轨道读写价格、时钟与九位三读门槛](../supplements/pricing/README.md) · [复算记录](../supplements/pricing/replay.log)

[第 90 轮 · 非线性摘要的读取门槛与全程改写预算](../supplements/lifetime/README.md) · [复算记录](../supplements/lifetime/replay.log)

[第 89 轮 · 独立原始位的限制与相关冲击下的刷新](../supplements/renewal/README.md) · [复算记录](../supplements/renewal/replay.log)

[第 88 轮 · 非线性摘要的最小宽度与信息寿命](../supplements/frontiers/README.md) · [复算记录](../supplements/frontiers/replay.log)

[第 87 轮 · 信息与计算的交换关系](../supplements/exchange/README.md) · [复算记录](../supplements/exchange/replay.log)

[第 86 轮 · 预测、计算与干预的统一框架](../supplements/unified/README.md) · [复算记录](../supplements/unified/replay.log)

[第 85 轮 · 整球变长编码与共边约束](../supplements/mixed/README.md) · [复算记录](../supplements/mixed/replay.log)

[第 84 轮 · 变长消息、计算时延与不可逆成本](../supplements/frontier/README.md) · [复算记录](../supplements/frontier/replay.log)

[第 83 轮 · 三体方向误差、最少消息与行动期限](../supplements/direction/README.md) · [复算记录](../supplements/direction/replay.log)

[第 82 轮 · 初态有误差，最晚何时干预](../supplements/uncertainty/README.md) · [复算记录](../supplements/uncertainty/replay.log)

[第 81 轮 · 预测精度、不可逆与最低干预费，三体解析应用](../supplements/decision/README.md) · [复算记录](../supplements/replay.log)

[可直接运行的模型与示例](../MODELS.md)

## 使用边界

帧数、标量数和状态维数分别计量。三体结果受短时与初态条件限制。

## 可以接着问

限制可测位置后，哪些下界仍适用？

相关分支　[双出口与噪声](risk.md) · [通信、记忆与计算](memory.md)

导出本分支　`python3 papers.py observe --json`
