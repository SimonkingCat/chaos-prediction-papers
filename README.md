# 混沌、预测与干预

**SimonkingCat** · Chaos, prediction and intervention · 45 篇研究稿 · 2027 年 1 月 1 日

[按编号找论文](guide/README.md)　·　[第一册 01–16](Chaos-Papers-v1.pdf)　·　[第二册 17–45](Chaos-Papers-v2.pdf)　·　[计算接口](MODELS.md)　·　[范围与勘误](REVIEW.md)

**给定能观测的信息，未来能预测到哪一步？如果再等一步，是否还来得及干预，要多花多少？**

第一次读，建议从 [多测一位有没有用](17-split/paper.pdf) 开始，再看 [知道总数还要观察谁](14-identities/paper.pdf)，最后看 [一边预报一边干预](16-active/paper.pdf)。

[最新研究补篇](supplements/README.md)　·　[报价精度与救援费用](supplements/decision/README.md)　·　[三体解析重建](supplements/analytic/README.md)　·　[最晚干预时刻](supplements/analytic/Intervention.md)

## 一条主线，七个分支

```mermaid
flowchart TD
    A["看清初态"] --> B["预报未来"] --> C["判断风险"] --> D["选择行动"]
    A --- A1["观测与三体"]
    A --- A2["双出口与噪声"]
    B --- B1["群体与名单"]
    B --- B2["码表与环"]
    B --- B3["通信与计算"]
    C --- C1["扰动与临界点"]
    D --- D1["不可逆与干预"]
```

| 我想知道 | 进入分支 | 从哪篇开始 |
|---|---|---|
| 要测什么，至少测几次？ | [观测与三体](guide/observe.md) | [第 01 篇](01-three-body/paper.pdf) |
| 多读一位，能少错多少？ | [双出口与噪声](guide/risk.md) | [第 17 篇](17-split/paper.pdf) |
| 只看哪些群体，能预测多远？ | [群体与观测名单](guide/groups.md) | [第 14 篇](14-identities/paper.pdf) |
| 同一条消息能覆盖多少未来？ | [码表与环形系统](guide/coding.md) | [第 09 篇](09-coding/paper.pdf) |
| 传得少，是否也能少算、少记？ | [通信、记忆与计算](guide/memory.md) | [第 24 篇](24-rotation/paper.pdf) |
| 预报误差何时会越过容许范围？ | [扰动、反馈与临界点](guide/dynamics.md) | [第 06 篇](06-cascade/paper.pdf) |
| 何时失去恢复能力，最晚何时出手，先保谁？ | [不可逆与干预](guide/action.md) | [第 15 篇](15-intervention/paper.pdf) |

每篇只归一个主分支，相关方向在分支页互相链接。读数次数、消息位数、运行记忆和干预费用分别计量。各篇使用不同的模型与时间单位。

## 直接使用

```sh
python3 papers.py action            # 找到干预相关的五篇
python3 papers.py 19 --verify       # 复核三体附加观测的算例
python3 models.py exit 6            # 无噪声对齐测量，最小错判率 1/16
```

[检索、复核与新增论文](USAGE.md) · [结构化目录](catalog.json) · [文件校验清单](SHA256SUMS)

英文正文均为 AI 辅助研究稿，未经独立同行评审。程序只核对各篇写明的计算与有限命题。连续偏移下八步预报能否用 12 位完成，仍然未定。

English readers can [browse the paper index](guide/README.md), [run the checks](USAGE.md) or download the two volumes above. These manuscripts make no priority claim.
