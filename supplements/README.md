# 从预测到最后行动时间

[首页](../README.md) · [45 篇原稿](../guide/README.md) · [直接计算](../MODELS.md#three-body) · [复核方法](../USAGE.md)

**从当前问题进入**　数据带误差时看[第 82 轮](uncertainty/README.md)。要对比精确初值或回查一般定理，见下面两项第 81 轮补篇。原始论文编号和两册内容不变。

| 问题 | 结论与证明 | 核验 |
|---|---|---|
| 82 · 三体初态有误差，还能等多久 | [全范围保证](uncertainty/Robust.md) · [最少读数](uncertainty/Sensing.md) · [方向比特](uncertainty/Orientation.md) | [分段级数](uncertainty/Segments.md) · [Lean 范围](uncertainty/Formal.md) · [复算](uncertainty/replay.log) |
| 81 · 由有限观测恢复三体互距 | [解析解](analytic/README.md) · [导数与首次越线](analytic/Local.md) · [精确初态干预](analytic/Intervention.md) | [解析复算](analytic/verification.log) · [干预复算](analytic/impulse.log) |
| 81 · 预测和干预怎样共用策略 | [统一判据](decision/README.md) · [五篇模型](decision/Networks.md) · [读数时延](decision/ActiveFrontier.md) · [编码下界](decision/PrefixBenchmark.md) | [固定测点](decision/portfolio.py) · [Lean 范围](decision/Core81.md) · [复算](replay.log) |

从仓库根目录运行。第一条查看最近的补篇，第二条重放第 82 轮的 Python 检查，第三条包含第 81 轮、五篇干预原稿及两轮 Lean 核验，需 Lean 4.33.1。最后一条筛选七群体传感器。

~~~sh
python3 -B papers.py latest
python3 -B supplements/uncertainty/run.py --python-only
python3 -B supplements/uncertainty/run.py --originals
python3 -B supplements/decision/portfolio.py --sites 3 --budget 18 --protection 2 --rate 8
~~~

SimonkingCat · AI 辅助研究，待独立审查。各项依赖指定的初值、动作、时间和信息条件。
