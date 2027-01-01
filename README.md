# 混沌、预测与干预

**观测有限，能预测多远？再等一步，是否还来得及干预，要多花多少？**

[45 篇论文索引](guide/README.md) · [第一册 01–16](Chaos-Papers-v1.pdf) · [第二册 17–45](Chaos-Papers-v2.pdf) · [研究补篇](supplements/README.md)

## 非线性摘要能把这十二条请求降到三读吗？

[第 92 轮 · 十二条请求、一般系统和改写上限](supplements/exchange92/README.md)　九位输入，两位任意摘要最坏恰需四读。保证最多三读恰需三位摘要。九个核心请求允许 3,001 种完整划分，但只要包含这九项，非线性就无法胜过线性。另给一般有限系统的读写定价，以及七群体首次达到最优读率需要的标签数。

[完整证明](supplements/exchange92/Twelve.md) · [一般定价](supplements/exchange92/General.md) · [时钟差距](supplements/exchange92/Three.md) · [硬写率](supplements/exchange92/Hard.md) · [直接计算](MODELS.md#exchange92) · [核验范围](supplements/exchange92/README.md#验证)

## 读取和改写同价，时钟能省多少？

[第 91 轮 · 读写合价与自适应三读](supplements/pricing/README.md)　七群体有六个记忆标签时，仅知道时刻奇偶，就能把每期最坏长期费用从 7 降到 6。五标签时需要更精细的时钟。另一条线上，九位输入的仿射三读已找到精确的十对保证门槛。不含第 92 轮核心结构的其他九位请求族仍待研究。

[无钟价格](supplements/pricing/Price.md) · [硬写率上限](supplements/pricing/Lower.md) · [时钟价格](supplements/pricing/Clock.md) · [九位三读](supplements/pricing/Nine.md) · [直接计算](MODELS.md#pricing)

## 长期平均趋于零，记忆就能停止改写吗？

[第 90 轮 · 非线性摘要与全程改写预算](supplements/lifetime/README.md)　在十状态例子中，即使长期平均趋零，三标签的最优最坏改写总数仍按时间平方根增长，第四个标签可把全程降至一次。七群体同时允许 104 种非临界冲击时，五标签恰需 9 次。另证独立原始位上三位摘要在两次自适应读取以内必可线性化。

[两位三读](supplements/lifetime/Two.md) · [三位两读](supplements/lifetime/Three.md) · [混合读取](supplements/lifetime/Mixed.md) · [全程预算](supplements/lifetime/Budget.md) · [时钟定价](supplements/lifetime/Rate.md) · [直接计算](MODELS.md#lifetime) · [核验范围](supplements/lifetime/Formal.md)

## 数据改变后，先前的答案还能用多久？

[第 89 轮 · 独立原始位与相关冲击](supplements/renewal/README.md)　两位摘要在两读以内必能线性化。独立坐标还得到小请求族的精确判据。三期反例中，临时决定写入将最优费用从 72 降到 60。七群体加入反复关停后，无钟时有 24 种掩码会迫使任意容量逐期改写。

[独立位判据](supplements/renewal/Few.md) · [信息寿命](supplements/renewal/Renew.md) · [冲击分类](supplements/renewal/Shock.md) · [随机冲击](supplements/renewal/Cycles.md) · [直接计算](MODELS.md#renewal) · [证明范围](supplements/renewal/Formal.md)

## 信息怎么存，什么时候重写？

[第 88 轮 · 非线性摘要的最小宽度与信息寿命](supplements/frontiers/README.md)　允许相关线性探测时，两位就能严格胜过仿射摘要，一位做不到。只读独立原始坐标时，四位摘要在 48 个输入位上把最坏读数从五次降到四次。原七群体在规定的 29 个初态上，用两位记忆和模 8 时钟即可永久逐步预测，无时钟时最多再改写一次。

[两位门槛](supplements/frontiers/Two.md) · [独立原始位](supplements/frontiers/Lift.md) · [动态刷新](supplements/frontiers/Dynamic.md) · [七群体](supplements/frontiers/DynamicSeven.md) · [直接计算](MODELS.md#refresh) · [证明范围](supplements/frontiers/Formal.md)

## 存一位，未来能少算多少？

[第 87 轮 · 信息与计算的交换关系](supplements/exchange/README.md)　单次在线节省不超过生成摘要的最少门数。允许多次独立调用时，一个共用中间结果可以反复省门。七群体准确预测下一步，最佳一位将最坏在线读取从五次降至三次。

[多位摘要的精确曲线](supplements/exchange/Multibit.md)　在 36 项重叠请求、探测彼此相关的构造中，五位仿射摘要最坏三读，五位非线性摘要只需两读。第六、七位没有收益，第八位又省一次。[预读和存储的联合判据](supplements/exchange/Layers.md) · [证明范围](supplements/exchange/Formal.md)

[缓存净值](supplements/exchange/Future.md) · [图上精确交换律](supplements/exchange/Structure.md) · [相关输入](supplements/exchange/Limits.md) · [七群体](supplements/exchange/Network.md) · [直接计算](MODELS.md#exchange)

## 同一份信息，能否既报得准又来得及行动？

[第 86 轮 · 预测、计算与干预的统一框架](supplements/unified/README.md)　给出有限情景的联合可行性判据、任意规模分块模型的精确解和七群体的 61 套资源方案。整球方向组还可用至多三条轴检出冲突。

[联合定理](supplements/unified/Theorem.md) · [任意规模](supplements/unified/Blocks.md) · [直接计算](MODELS.md#joint) · [三轴检验](supplements/unified/Sphere.md) · [形式化范围](supplements/unified/Formal.md)

## 覆盖整球，变长码能超过五位定长吗？

[第 85 轮 · 整球变长编码与共边约束](supplements/mixed/README.md)　剩下的 11 种长度组合中，已排除四位码有 2、3、11、12 条的全部情况。4 至 10 条仍未定。即使有优势，每位允许耗时的提升也小于 **0.285%**。

[ATC、ATG 与 SAC](supplements/mixed/ATC.md) · [11 套可执行码表](supplements/mixed/Witnesses.md) · [最接近的方案为何仍会失败](supplements/mixed/Ten.md) · [Lean 范围](supplements/mixed/Formal85.md)

## 先把紧急消息发完，能多争取多少时间？

[第 84 轮 · 变长消息、计算时延与不可逆成本](supplements/frontier/README.md)　七群体网络要准确报价并以 18 以内完成救援，变长消息可把每位用时的上确界从 1/4 步提高到 1/2 步。三体初始方向分布在五个小球帽时，8 档允许的每位耗时提高约 46.893%。整球能否提高仍待判定。

[直接计算救援费](MODELS.md#serial) · [一般判据](supplements/frontier/Theorem.md) · [连续球帽](supplements/frontier/Five.md) · [整球上界](supplements/frontier/Edge.md) · [上一轮方向与误差](supplements/direction/README.md)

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

**SimonkingCat** · 2027 年 1 月 2 日 · AI 辅助研究稿，未经独立同行评审。连续偏移下八步预测能否只用 12 位[仍待判定](31-continuous/README.md)。

Chaos, prediction and intervention · [English titles and PDFs](guide/README.md) · [Reproduction](USAGE.md#reproduction) · No priority claim.
