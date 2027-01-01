# 观测与三体

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**要测什么，至少测几次？** 短窗互距要测几帧看 01，增加哪些读数看 19。预测与行动期限见[第 93 轮](../supplements/horizon/README.md)。

**输入**　动力方程、初态范围、传感器、历史窗与目标精度。　**输出**　观测帧数、附加标量数、误差放大或状态维数。

**适用范围**　帧数、标量数和状态维数分别计量。三体结果受短时与初态条件限制。

**可继续追问**　限制可测位置后，哪些下界仍适用？

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [01 · 三体互距要测多少次](../01-three-body/paper.pdf) | 无碰撞短窗中，同步测三边，平面四帧、空间六帧足够。增加指定潮汐标量后，空间三帧恰好。 | [说明](../01-three-body/README.md) · [源码](../01-three-body/paper.tex) · [程序](../01-three-body/verify.py) · [记录](../01-three-body/verification.log) |
| [19 · 三体预测最少还要加几个读数](../19-sensors/paper.pdf) | 已有三条带标号距离记录时，要使短时误差放大有常数上界，允许共线须加 7 个标量，满足指定面积余量须加 6 个。 | [说明](../19-sensors/README.md) · [源码](../19-sensors/paper.tex) · [程序](../19-sensors/check.py) · [记录](../19-sensors/verification.log) |
| [18 · 短观测窗会把误差放大多少](../18-jets/paper.pdf) | 用有限阶输出导数区分最坏放大与小误差放大。指数相同，固定误差下的表现仍可能不同。 | [说明](../18-jets/README.md) · [源码](../18-jets/paper.tex) · [程序](../18-jets/check.py) · [记录](../18-jets/verification.log) |
| [20 · 多项式动力学的观测窗口](../20-visibility/paper.pdf) | 一般微分秩与全域可区分性需要不同的检查长度。用双状态多项式理想核对后者。 | [说明](../20-visibility/README.md) · [源码](../20-visibility/paper.tex) · [程序](../20-visibility/check.py) · [记录](../20-visibility/verification.log) |
| [21 · 解码光滑性与最低预测维数](../21-regularity/paper.pdf) | 带符号尺度的幂次观测中，要求解码器可微可能比只要求连续多用一个实坐标。 | [说明](../21-regularity/README.md) · [源码](../21-regularity/paper.tex) · [程序](../21-regularity/check.py) · [记录](../21-regularity/verification.log) |
| [22 · 读数相同，最小同步维数却不同](../22-synchrony/paper.pdf) | 两套光滑系统给出相同的未来读数。要求每步重新编码一致时，一套需一维，另一套需二维。 | [说明](../22-synchrony/README.md) · [源码](../22-synchrony/paper.tex) · [程序](../22-synchrony/check.py) · [记录](../22-synchrony/verification.log) |
| [23 · 自动筛选不受未知输入影响的宏观量](../23-protected/paper.pdf) | 给出固定多项式字典上的终止算法，并说明何时能用额外证书覆盖任意次数。 | [说明](../23-protected/README.md) · [源码](../23-protected/paper.tex) · [程序](../23-protected/check.py) · [记录](../23-protected/verification.log) |

相关轮次　[93](../supplements/horizon/README.md) · [92](../supplements/exchange92/README.md) · [91](../supplements/pricing/README.md) · [90](../supplements/lifetime/README.md) · [89](../supplements/renewal/README.md) · [88](../supplements/frontiers/README.md) · [87](../supplements/exchange/README.md) · [86](../supplements/unified/README.md) · [85](../supplements/mixed/README.md) · [84](../supplements/frontier/README.md) · [83](../supplements/direction/README.md) · [82](../supplements/uncertainty/README.md) · [81](../supplements/decision/README.md)　[摘要与复核记录](../supplements/README.md)

相关分支　[双出口与噪声](risk.md) · [通信、记忆与计算](memory.md) · [计算接口](../MODELS.md)

导出本分支　`python3 papers.py observe --json`
