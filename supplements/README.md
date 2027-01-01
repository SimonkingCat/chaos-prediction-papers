# 研究补篇 · 从预报到最后行动日

**SimonkingCat · 2027-01-01 · AI 辅助研究，待独立审查**

[论文总目录](../README.md) · [统一判据](decision/README.md) · [三体解析解](analytic/README.md) · [三体干预证书](analytic/Intervention.md) · [复算记录](replay.log)

两份补篇衔接既有手稿，未改动 01–45 的原始编号、正文或合订本。命题依赖各自的输入精度、时钟、动作和费用规则。

| 想核对的结论 | 证明与数据 |
|---|---|
| 增加的最低费用与损失的行动窗口如何相等 | [一般判据](decision/README.md)、[Lean 证据边界](decision/Core81.md) |
| 为什么预测报价更准，救援反而可能更贵 | [五篇模型的对照和推导](decision/Networks.md)、[固定测点接口](decision/portfolio.py) |
| 每读一次要等一步时，什么还来得及问 | [有时延读数和真实分支计费](decision/ActiveFrontier.md)、[任意二元问题下界](decision/PrefixBenchmark.md) |
| 同一时刻的导数怎样支持三体解析重建 | [需要的导数、误差和首次越线](analytic/Local.md)、[重标时间及潮汐读数](analytic/README.md) |
| 三体越过距离阈值前，最晚何时还能改变结果 | [一次限幅脉冲模型的证明](analytic/Intervention.md)、[整数证书](analytic/impulse.log) |

## 从仓库根目录重跑

~~~sh
python3 -B supplements/decision/run.py --python-only
python3 -B supplements/decision/run.py --originals
python3 -B supplements/decision/portfolio.py --sites 3 --budget 18 --protection 2 --rate 8
~~~

第一条只需 Python 3.10 或以上版本标准库。第二条还重跑第 15、16、43、44、45 篇的原始检查，并使用 Lean 4.33.1，可设置环境变量 LEAN。第三条查询一组固定传感器能否同时满足两种不同任务。具体数字依赖程序枚举或数值包络，一般分析依赖书面证明，Lean 检查的是明确列出的抽象命题。
