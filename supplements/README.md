# 研究补篇

[首页](../README.md) · [编号论文](../guide/README.md) · [计算接口](../MODELS.md) · [复核方法](../USAGE.md)

点轮次读结论和证明。运行 `python3 -B papers.py latest --verify` 复核最近一轮。用 r 加轮次号替换 latest 可复核指定轮次。

| 轮次与正文 | 结论或范围 | 复核 |
|---|---|---|
| [第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](horizon/README.md) | 三体全误差盒算例（固定方向，容差 0.0005，预算 8 档）中，最晚出手约在 0.00563328，预测有效至约 0.00996928（模型时间）。 | [程序](horizon/run.py) · [记录](horizon/replay.log) |
| [第 92 轮 · 十二项非线性判定、一般系统读写价格与时钟](exchange92/README.md) | 给定十二项用两位任意摘要仍需四读，另有一般系统读写定价。 | [程序](exchange92/run.py) · [记录](exchange92/replay.log) |
| [第 91 轮 · 同轨道读写价格、时钟与九位三读门槛](pricing/README.md) | 读写合价、模时钟、九位三读的十对保证门槛。 | [程序](pricing/run.py) · [记录](pricing/replay.log) |
| [第 90 轮 · 非线性摘要的读取门槛与全程改写预算](lifetime/README.md) | 低读深线性化，区分全程改写与长期平均预算。 | [程序](lifetime/run.py) · [记录](lifetime/replay.log) |
| [第 89 轮 · 独立原始位的限制与相关冲击下的刷新](renewal/README.md) | 独立位判据，以及相关冲击下的刷新费用。 | [程序](renewal/run.py) · [记录](renewal/replay.log) |
| [第 88 轮 · 非线性摘要的最小宽度与信息寿命](frontiers/README.md) | 相关探测与独立位上，非线性摘要严格占优的构造。 | [程序](frontiers/run.py) · [记录](frontiers/replay.log) |
| [第 87 轮 · 信息与计算的交换关系](exchange/README.md) | 一位摘要能省多少在线读取，取决于制备和复用规则。 | [程序](exchange/run.py) · [记录](exchange/replay.log) |
| [第 86 轮 · 预测、计算与干预的统一框架](unified/README.md) | 共同报告、冲突组、计算与行动的联合判据。 | [程序](unified/run.py) · [记录](unified/replay.log) |
| [第 85 轮 · 整球变长编码与共边约束](mixed/README.md) | 整球变长码仍有七种未决组合，可能收益小于 0.285%。 | [程序](mixed/run.py) · [记录](mixed/replay.log) |
| [第 84 轮 · 变长消息、计算时延与不可逆成本](frontier/README.md) | 联合计入编码长度、计算延迟与干预费。 | [程序](frontier/run.py) · [记录](frontier/replay.log) |
| [第 83 轮 · 三体方向误差、最少消息与行动期限](direction/README.md) | 相关误差下的方向消息，以及整球定长基准。 | [程序](direction/run.py) · [记录](direction/replay.log) |
| [第 82 轮 · 初态有误差，最晚何时干预](uncertainty/README.md) | 三体误差盒的最低档位、最少观测与最后脉冲日期。 | [程序](uncertainty/run.py) · [记录](uncertainty/replay.log) |
| [第 81 轮 · 预测精度、不可逆与最低干预费，三体解析应用](decision/README.md) | 共同策略与预算对偶，另有三体无碰撞区间上的参数级数。 | [程序](decision/run.py) · [记录](replay.log) |

第 81 轮另见[三体参数级数](analytic/README.md)和[最晚干预](analytic/Intervention.md)。

SimonkingCat · AI 辅助研究稿，待独立复核。
