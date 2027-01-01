# 通信、记忆与计算

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**传得少，是否也能少算、少记？** 先用 24 分开看初始消息和运行记忆。关心编码计算量时对照 13 与 41，要求预报轨道合法时看 26。

**输入**　发送方已知信息、精度、时长、解码器约束和计费方式。　**输出**　初始消息位数、运行状态数、逻辑门数或长期通信速率。

**适用范围**　免费解码、无外部时钟、同步更新、输出真实轨道这几种条件不能互换。

**可继续追问**　增加一种解码限制时，额外成本只影响常数，还是会改变长期速率？

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [24 · 初始通信和运行记忆的精确交换](../24-rotation/paper.pdf) | 百万次无时钟相位预报中，初始消息从 3 位增至 4 位，最少运行记忆从 23 位降至 13 位。 | [说明](../24-rotation/README.md) · [源码](../24-rotation/paper.tex) · [程序](../24-rotation/check.py) · [记录](../24-rotation/verification.log) |
| [25 · 混沌读数的三种记忆增长规律](../25-fibonacci/paper.pdf) | 只改变观测权重，所需状态数就能恒为一、线性增长，或精确等于斐波那契数。 | [说明](../25-fibonacci/README.md) · [源码](../25-fibonacci/paper.tex) · [程序](../25-fibonacci/check.py) · [记录](../25-fibonacci/verification.log) |
| [13 · 编码计算量与最短消息](../13-computation/paper.pdf) | 研究双向约化何时保留整条成本曲线，以及该方法的适用边界。 | [说明](../13-computation/README.md) · [源码](../13-computation/paper.tex) · [程序](../13-computation/check.py) · [记录](../13-computation/verification.log) |
| [41 · 同样只发一位，编码计算量为什么不同](../41-gatecost/paper.pdf) | 允许任意二输入布尔门时，指定任务的一位预报误差在第 n+1 门从 3/8 降至 3/16。 | [说明](../41-gatecost/README.md) · [源码](../41-gatecost/paper.tex) · [程序](../41-gatecost/check.py) · [记录](../41-gatecost/verification.log) |
| [26 · 预报本身必须是合法轨道的代价](../26-fold/paper.pdf) | 只观察圆周平方映射的实部。在给定粗容差区间内，要求预报遵循原方程会提高长期成本。 | [说明](../26-fold/README.md) · [源码](../26-fold/paper.tex) · [程序](../26-fold/check.py) · [记录](../26-fold/verification.log) |
| [27 · 环面预报的增长率和精度成本](../27-torus/paper.pdf) | 有限步可恢复观测频率时，消息长度由扩张、单位模约旦块和精度共同决定。 | [说明](../27-torus/README.md) · [源码](../27-torus/paper.tex) · [程序](../27-torus/check.py) · [记录](../27-torus/verification.log) |
| [28 · 提前知道局部放大最快的变量能省多少位](../28-coupled/paper.pdf) | 四维反馈例预报 1,001 帧恰需 1,336 位。在指定容差下，免费告知该变量初值也不省位。 | [说明](../28-coupled/README.md) · [源码](../28-coupled/paper.tex) · [程序](../28-coupled/check.py) · [记录](../28-coupled/verification.log) |
| [29 · 一维可见流的两种长期成本](../29-lineflow/paper.pdf) | 固定误差时，所需位数有界或随时长按对数增长。临界误差需检验端点附近的单侧读数。 | [说明](../29-lineflow/README.md) · [源码](../29-lineflow/paper.tex) · [程序](../29-lineflow/check.py) · [记录](../29-lineflow/verification.log) |

相关轮次　[92](../supplements/exchange92/README.md) · [91](../supplements/pricing/README.md) · [90](../supplements/lifetime/README.md) · [89](../supplements/renewal/README.md) · [88](../supplements/frontiers/README.md) · [87](../supplements/exchange/README.md) · [86](../supplements/unified/README.md) · [85](../supplements/mixed/README.md) · [84](../supplements/frontier/README.md) · [83](../supplements/direction/README.md)　[摘要与复核记录](../supplements/README.md)

相关分支　[码表与环形系统](coding.md) · [观测与三体](observe.md) · [计算接口](../MODELS.md)

导出本分支　`python3 papers.py memory --json`
