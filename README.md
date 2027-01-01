# 混沌、预测与干预

**观测有限，能预测多远？再等一步，是否还来得及干预，要多花多少？**

[45 篇论文索引](guide/README.md) · [第一册 01–16](Chaos-Papers-v1.pdf) · [第二册 17–45](Chaos-Papers-v2.pdf) · [研究补篇](supplements/README.md)

<!-- current -->
**[第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](supplements/horizon/README.md)**　同一预测期限可能对应不同费用。给出三体费用分界和混沌映射中等待一步的代价。 [复核记录](supplements/horizon/replay.log)
<!-- /current -->

## 先选问题

| 想得到什么 | 从哪里开始 |
|---|---|
| 一条轨道还能预测多久 | [三体互距](01-three-body/README.md) · [观测误差](guide/observe.md) · [双出口风险](guide/risk.md) |
| 消息、记忆和计算如何权衡 | [码表与环](guide/coding.md) · [信息与计算](guide/memory.md) · [动力学临界点](guide/dynamics.md) |
| 什么时候行动，先保护谁 | [群体观测](guide/groups.md) · [干预预算](guide/action.md) · [统一判据](supplements/unified/README.md) |

## 计算与复核

~~~sh
python3 -B papers.py latest
python3 -B papers.py latest --verify --python-only
python3 -B models.py --help
~~~

[运行复核](USAGE.md) · [计算接口](MODELS.md) · [适用范围与勘误](REVIEW.md) · [结构化目录](catalog.json) · [文件校验](SHA256SUMS)

**SimonkingCat** · 2027 年 1 月 2 日 · AI 辅助研究稿，未经独立同行评审。连续偏移下八步预测能否只用 12 位[仍待判定](31-continuous/README.md)。

Chaos, prediction and intervention · [English titles and PDFs](guide/README.md) · [Reproduction](USAGE.md#reproduction) · No priority claim.
