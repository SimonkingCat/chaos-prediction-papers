# 从预测到最后行动时间

[首页](../README.md) · [45 篇原稿](../guide/README.md) · [直接计算](../MODELS.md#three-body) · [复核方法](../USAGE.md)

**从当前问题进入**　十二条请求与一般系统的读写上限看[第 92 轮](exchange92/README.md)，读写合价、时钟和九位三读看[第 91 轮](pricing/README.md)，独立位低读深和全程改写预算看[第 90 轮](lifetime/README.md)，独立位判据与相关冲击看[第 89 轮](renewal/README.md)，非线性摘要和动态刷新看[第 88 轮](frontiers/README.md)，信息与计算交换看[第 87 轮](exchange/README.md)，联合框架与时延成本看[第 86 轮](unified/README.md)，整球变长极限看[第 85 轮](mixed/README.md)，变长消息看[第 84 轮](frontier/README.md)，方向未知看[第 83 轮](direction/README.md)，初态有界看[第 82 轮](uncertainty/README.md)。要对比精确初值或回查一般定理，见下面两项第 81 轮补篇。原始论文编号和两册内容不变。

| 问题 | 结论与证明 | 核验 |
|---|---|---|
| 92 · 非线性能否减少必读位数 | [十二项判定](exchange92/Twelve.md) · [一般系统](exchange92/General.md) · [完整时钟](exchange92/Three.md) · [硬写率](exchange92/Hard.md) | [形式化](exchange92/README.md#验证) · [复核](exchange92/run.py) · [记录](exchange92/replay.log) |
| 91 · 一次读取能换几次改写 | [联合价格](pricing/Price.md) · [时钟](pricing/Clock.md) · [硬预算](pricing/Lower.md) · [三读门槛](pricing/Nine.md) | [复核](pricing/run.py) · [记录](pricing/replay.log) |
| 90 · 有多少次改写不可避免 | [两位](lifetime/Two.md) · [三位](lifetime/Three.md) · [混合读取](lifetime/Mixed.md) · [七群体](lifetime/Budget.md) | [时钟](lifetime/Rate.md) · [期望](lifetime/Mean.md) · [Lean 范围](lifetime/Formal.md) · [复算](lifetime/replay.log) |
| 89 · 信息在冲击后还能用吗 | [独立原始位](renewal/Few.md) · [刷新与反例](renewal/Renew.md) · [时钟定价](renewal/Shock.md) | [闭轨与期望](renewal/Cycles.md) · [Lean 范围](renewal/Formal.md) · [复算](renewal/replay.log) |
| 88 · 是否值得改写同一份信息 | [两位门槛](frontiers/Two.md) · [原始独立位](frontiers/Lift.md) · [何时刷新](frontiers/Dynamic.md) | [七群体长期预测](frontiers/DynamicSeven.md) · [Lean 范围](frontiers/Formal.md) · [复算](frontiers/replay.log) |
| 87 · 一位信息究竟能省多少计算 | [缓存净值](exchange/Future.md) · [图与非线性任务](exchange/Structure.md) · [极值](exchange/Limits.md) · [探测次数](exchange/Transfers.md) · [多位曲线](exchange/Multibit.md) · [预读和存储](exchange/Layers.md) | [七群体](exchange/Network.md) · [Lean 范围](exchange/Formal.md) · [复算](exchange/replay.log) |
| 86 · 同一条消息如何兼顾预测与行动 | [联合定理](unified/Theorem.md) · [分块模型](unified/Blocks.md) · [七群体](unified/Network.md) · [三轴检验](unified/Sphere.md) | [路径行列式](unified/Cycles.md) · [Lean 范围](unified/Formal.md) · [复算](unified/replay.log) |
| 85 · 整球能否超过定长 | [ATC、ATG 与 SAC](mixed/ATC.md) · [长度归约](mixed/Formal85.md) · [11 套码表](mixed/Witnesses.md) | [排除与剩余范围](mixed/README.md) · [复算](mixed/replay.log) |
| 84 · 处理与通信要多久才来得及 | [一般判据](frontier/Theorem.md) · [七群体](frontier/Network.md) · [五球帽](frontier/Five.md) | [整球](frontier/README.md) · [Lean 范围](frontier/FormalSphere.md) · [复算](frontier/replay.log) |
| 83 · 多少方向信息足以按期行动 | [共同方向](direction/Dynamics.md) · [精确容噪](direction/Noise.md) · [定长通信](direction/Latency.md) | [球面覆盖](direction/Upper32.md) · [Lean 范围](direction/Formal.md) · [复算](direction/replay.log) |
| 82 · 三体初态有误差，还能等多久 | [全范围保证](uncertainty/Robust.md) · [最少读数](uncertainty/Sensing.md) · [方向比特](uncertainty/Orientation.md) | [分段级数](uncertainty/Segments.md) · [Lean 范围](uncertainty/Formal.md) · [复算](uncertainty/replay.log) |
| 81 · 由有限观测恢复三体互距 | [解析解](analytic/README.md) · [导数与首次越线](analytic/Local.md) · [精确初态干预](analytic/Intervention.md) | [解析复算](analytic/verification.log) · [干预复算](analytic/impulse.log) |
| 81 · 预测和干预怎样共用策略 | [统一判据](decision/README.md) · [五篇模型](decision/Networks.md) · [读数时延](decision/ActiveFrontier.md) · [编码下界](decision/PrefixBenchmark.md) | [固定测点](decision/portfolio.py) · [Lean 范围](decision/Core81.md) · [复算](replay.log) |

本轮在仓库根目录运行 `python3 -B supplements/exchange92/run.py`，或加 `--python-only` 跳过 C++ 和 Lean。以下为前轮命令。第一条查看最近的补篇，第二条重放第 85 轮的纯 Python 检查，跳过两条与三条短码的 C++ 枚举，第三条包含第 81–85 轮、五篇干预原稿及五轮 Lean 核验，需 C++17 和 Lean 4.33.1。最后一条筛选七群体传感器。

~~~sh
python3 -B papers.py latest
python3 -B supplements/mixed/run.py --python-only
python3 -B supplements/mixed/run.py --originals
python3 -B supplements/decision/portfolio.py --sites 3 --budget 18 --protection 2 --rate 8
~~~

SimonkingCat · AI 辅助研究，待独立审查。各项依赖指定的初值、动作、时间和信息条件。
