# 混沌、预测与干预

**观测有限，能预测多远？再等一步，是否还来得及干预，要多花多少？**

[45 篇论文索引](guide/README.md) · [第一册 01–16](Chaos-Papers-v1.pdf) · [第二册 17–45](Chaos-Papers-v2.pdf) · [研究补篇](supplements/README.md)

## 三体干预要知道多少方向信息？

[第 83 轮 · 方向、误差和行动期限](supplements/direction/README.md)　在一组位置、速度和方向相关的初态中，6 档必须在约 0.000108 前行动。一比特的带噪读数能把期限延长到约 0.002305。换成方向遍及整球、误差独立的模型，6 档立即行动至少需要 18 种方向消息。

[共同方向计算](MODELS.md#direction) · [一比特容噪上限](supplements/direction/Noise.md) · [球面覆盖](supplements/direction/Upper32.md) · [传输时延](supplements/direction/Latency.md)

## 从一个三体算例开始

[初态有误差，最晚何时干预](supplements/uncertainty/README.md)　同一套单次脉冲规则下，已知中心初态时，立即行动的最低费用是 **3**。要保证规定范围内所有初态都安全，最低费用升至 **6**。这两个数只适用于文中的模型。

[三体互距的解析重建](supplements/analytic/README.md) · [精确初态的干预期限](supplements/analytic/Intervention.md) · [预测精度、预算和行动窗口的关系](supplements/decision/README.md)

## 按问题找结论

| 问题 | 分支导读与复算记录 | 首篇全文 |
|---|---|---|
| 至少测几次，才能预测三体互距？ | [观测与三体](guide/observe.md) | [01](01-three-body/paper.pdf) |
| 多读一位，能少错多少？ | [双出口与噪声](guide/risk.md) | [17](17-split/paper.pdf) |
| 已知总数，还要观察谁？ | [群体与观测名单](guide/groups.md) | [14](14-identities/paper.pdf) |
| 一条消息能覆盖多少种未来？ | [码表与环形系统](guide/coding.md) | [09](09-coding/paper.pdf) |
| 多发一位能省多少记忆？ | [通信、记忆与计算](guide/memory.md) | [24](24-rotation/paper.pdf) |
| 预报误差何时超标？ | [扰动、反馈与临界点](guide/dynamics.md) | [06](06-cascade/paper.pdf) |
| 何时失去恢复机会，先保谁？ | [不可逆与干预](guide/action.md) | [15](15-intervention/paper.pdf) |

首次阅读可按 [17 · 观测收益](17-split/paper.pdf) → [14 · 选择测点](14-identities/paper.pdf) → [16 · 边预测边干预](16-active/paper.pdf) 了解主线。

[运行复核](USAGE.md) · [计算接口](MODELS.md) · [适用范围与勘误](REVIEW.md) · [结构化目录](catalog.json) · [文件校验](SHA256SUMS)

**SimonkingCat** · 2027 年 1 月 1 日 · AI 辅助研究稿，未经独立同行评审。连续偏移下八步预测能否只用 12 位[仍待判定](31-continuous/README.md)。

Chaos, prediction and intervention · [English titles and PDFs](guide/README.md) · [Reproduction](USAGE.md#reproduction) · No priority claim.
