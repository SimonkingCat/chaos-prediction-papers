# 混沌系统的预测与干预

**预测仍然准确时，干预可能已经太迟。** 没有新观测、任务不争用资源且最优值可取时，两项保证能同时维持到较早的期限。

<!-- current -->
**[第 93 轮](supplements/horizon/README.md)**　三体全误差盒算例（固定方向，容差 0.0005，预算 8 档）中，最晚出手约在 0.00563328，预测有效至约 0.00996928（模型时间）。 [复核记录](supplements/horizon/replay.log)
<!-- /current -->

[共同决策](supplements/unified/README.md) · [ATC、ATG、SAC](supplements/horizon/Response.md) · [七个分支](guide/README.md#next) · [45 篇论文](guide/README.md#papers) · [历轮补篇](supplements/README.md)

| 已知结果 | 仍待判定 |
|---|---|
| [三体方向](supplements/direction/Latency.md) · 整球、8 档、零处理时延下，定长最优为 5 位 | [变长码还剩 7 种组合](supplements/mixed/README.md)，每位传输时间能否更长？ |
| [八步预测](09-coding/README.md) · 十一格偏移、容差 0.5，恰需 12 位 | [连续偏移](31-continuous/README.md)的公开证书给出 2,959 至 7,337 行，4,096 行够吗？ |
| [九位输入](supplements/exchange92/README.md) · 指定十二项用两位摘要，最坏恰需四读 | [其他请求族](supplements/exchange92/Twelve.md)能否靠非线性从四读降到三读？ |

**复算三体**　在根目录运行 `python3 -B models.py horizon`。立即行动需 6 档，等到预测期限就来不及。

[计算接口](MODELS.md) · [复核步骤](USAGE.md) · [范围与勘误](REVIEW.md) · [校验](SHA256SUMS)

SimonkingCat · AI 辅助研究稿，未经独立同行评审。 [English index](guide/README.md#papers)
