# 不可逆与干预

[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)

**何时失去恢复能力，最晚何时出手，先保谁？** 共同加权输入用 15。依次观察和救援看 16。连续反馈、传播时延、反复冲击分别看 43、44、45。

输入包括群体初态或候选集、传播时延、可用动作、费用、预算与冲击模型。

结果包括自然结局、首次不可恢复时刻、预算内最晚干预、最低费或保证恢复的策略。

| 论文 | 结论与适用条件 | 复核 |
|---|---|---|
| [15 · 失守日期、最晚干预与最低费](../15-intervention/paper.pdf) | 共享加权输入的阈值网络中，用两个候选时长求最优费用。 | [说明](../15-intervention/README.md) · [源码](../15-intervention/paper.tex) · [程序](../15-intervention/check.py) · [记录](../15-intervention/verification.log) |
| [16 · 一边预报，一边干预](../16-active/paper.pdf) | 七群体实例中，联合任务从五读增至六读，最坏费用由 30 降至 18。 | [说明](../16-active/README.md) · [源码](../16-active/paper.tex) · [程序](../16-active/check.py) · [记录](../16-active/verification.log) |
| [43 · 异质平滑反馈的恢复阈值和最少读数](../43-signals/paper.pdf) | 反推预算阈值计算最小恢复费用。单个探头能区分校准集，未必能判定全域出口。 | [说明](../43-signals/README.md) · [源码](../43-signals/paper.tex) · [程序](../43-signals/check.py) · [记录](../43-signals/verification.log) |
| [44 · 传输滞后何时反而有利于恢复](../44-lag/paper.pdf) | 七群体反例中，增加滞后能挽救原先无法恢复的全零态。另核对最少测点和整数读数量程。 | [说明](../44-lag/README.md) · [源码](../44-lag/paper.tex) · [程序](../44-lag/check.py) · [记录](../44-lag/verification.log) |
| [45 · 反复冲击下持续保护需要多少钱](../45-guard/paper.pdf) | 在指定七群体模型中，核验 56 种容量和观测预算组合，给出非负读数价格下的最优长期费用。 | [说明](../45-guard/README.md) · [源码](../45-guard/paper.tex) · [程序](../45-guard/check.py) · [记录](../45-guard/verification.log) |

[第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](../supplements/horizon/README.md) · [复算记录](../supplements/horizon/replay.log)

[第 86 轮 · 预测、计算与干预的统一框架](../supplements/unified/README.md) · [复算记录](../supplements/unified/replay.log)

[第 85 轮 · 整球变长编码与共边约束](../supplements/mixed/README.md) · [复算记录](../supplements/mixed/replay.log)

[第 84 轮 · 变长消息、计算时延与不可逆成本](../supplements/frontier/README.md) · [复算记录](../supplements/frontier/replay.log)

[第 83 轮 · 三体方向误差、最少消息与行动期限](../supplements/direction/README.md) · [复算记录](../supplements/direction/replay.log)

[第 82 轮 · 初态有误差，最晚何时干预](../supplements/uncertainty/README.md) · [复算记录](../supplements/uncertainty/replay.log)

[第 81 轮 · 预测精度、不可逆与最低干预费，三体解析应用](../supplements/decision/README.md) · [复算记录](../supplements/replay.log)

[可直接运行的模型与示例](../MODELS.md)

## 使用边界

已知初态的最低费用和观测受限时的最坏保证费用不同。预算先耗尽也不等于系统已不可恢复。

## 可以接着问

两个初态预报相同却要求不同首动时，最少还需补充哪一项观测？

相关分支　[群体与观测名单](groups.md) · [扰动、反馈与临界点](dynamics.md)

导出本分支　`python3 papers.py action --json`
