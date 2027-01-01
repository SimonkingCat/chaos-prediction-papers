<a id="next"></a>

# 七个研究分支

[首页](../README.md) · [按编号查论文](#papers) · [历轮补篇](../supplements/README.md) · [计算](../MODELS.md) · [复核](../USAGE.md)

最新补篇　[第 93 轮 · 从动力学方程推导预测期限、最晚行动与最低费用](../supplements/horizon/README.md)

点分支看输入、输出和适用条件，点编号看算例。右栏列出本项目尚未回答的问题。

| 分支 | 已知结果举例 | 可继续追问 |
|---|---|---|
| [观测与三体](observe.md) | [01](../01-three-body/README.md) 无碰撞短窗中，同步测三边，平面四帧、空间六帧足够。增加指定潮汐标量后，空间三帧恰好。 | 限制可测位置后，哪些下界仍适用？ |
| [双出口与噪声](risk.md) | [17](../17-split/README.md) 在指定含噪父格内，刻度平移超过半个细格后，再细分才会降低错判率。 | 换一个噪声分布后，能否仍用局部判据识别无效的刻度细分？ |
| [群体与观测名单](groups.md) | [40](../40-horizons/README.md) 由最小冲突集合首次出现的时间确定检验长度。五人模型可在前三步都通过，第四步才失效。 | 如果读数有时间延迟，原本足够的名单何时会失效？ |
| [码表与环形系统](coding.md) | [31](../31-continuous/README.md) 误差为 1/2 时，随文证书给出 2,959 行下界和 7,337 行上界。12 位是否足够仍未判定。 | 连续偏移的八步预测在误差 1/2 时，4,096 行是否足够？ |
| [通信、记忆与计算](memory.md) | [41](../41-gatecost/README.md) 允许任意二输入布尔门时，指定任务的一位预报误差在第 n+1 门从 3/8 降至 3/16。 | 增加一种解码限制时，额外成本只影响常数，还是会改变长期速率？ |
| [扰动、反馈与临界点](dynamics.md) | [37](../37-flux/README.md) 比较两种守恒耦合。即使温度变化一致很小，指定源项也能使长期每步通信成本严格为正。 | 守恒反馈的正速率区间与充分上界之间，精确临界点在哪里？ |
| [不可逆与干预](action.md) | [16](../16-active/README.md) 七群体实例中，联合任务从五读增至六读，最坏费用由 30 降至 18。 | 推广到一般异质网络，能否用少量观测保证选对首个动作？ |

<a id="papers"></a>

## 按编号查论文

[第一册 01–16](../Chaos-Papers-v1.pdf) · [第二册 17–45](../Chaos-Papers-v2.pdf) · [范围与勘误](../REVIEW.md)

中文标题打开 PDF，英文标题打开说明与程序。论文编号与研究轮次分开计数。

| 编号 | 研究稿 | 分支 | 册 / 页 |
|---|---|---|---|
| 01 | [三体互距要测多少次](../01-three-body/paper.pdf)<br>[How many observations predict Newtonian three-body distances?](../01-three-body/README.md) | [观测与三体](observe.md) | 1 / 3–17 |
| 02 | [双出口系统的最小错判率](../02-exit/paper.pdf)<br>[Sharp Small-Noise Constants for a Two-Exit Map](../02-exit/README.md) | [双出口与噪声](risk.md) | 1 / 18–21 |
| 03 | [哪些噪声让细分刻度仍然有用](../03-digits/paper.pdf)<br>[Exceptional Noise Widths in Quantized Exit Prediction](../03-digits/README.md) | [双出口与噪声](risk.md) | 1 / 22–25 |
| 04 | [用三项谱熵估计观测收益](../04-entropy/paper.pdf)<br>[Estimating the Gain from a Finer Observation](../04-entropy/README.md) | [双出口与噪声](risk.md) | 1 / 26–30 |
| 05 | [从相邻初态的分歧估计预测风险](../05-modulus/paper.pdf)<br>[From Local Disagreement to Prediction Risk](../05-modulus/README.md) | [双出口与噪声](risk.md) | 1 / 31–34 |
| 06 | [持续扰动下的最优预测半径](../06-cascade/paper.pdf)<br>[Exact Prediction Radii for Cooperative Networks](../06-cascade/README.md) | [扰动、反馈与临界点](dynamics.md) | 1 / 35–38 |
| 07 | [长期预报的两条临界线](../07-feedback/paper.pdf)<br>[Two Thresholds for Long-Term Forecasts of a Driven Mean-Field Map](../07-feedback/README.md) | [扰动、反馈与临界点](dynamics.md) | 1 / 39–42 |
| 08 | [相同局部统计下的群体预测](../08-scaling/paper.pdf)<br>[Majority Forecasts with Identical Proper Marginals and Different Memory Scales](../08-scaling/README.md) | [群体与观测名单](groups.md) | 1 / 43–46 |
| 09 | [十一格偏移与八列预测的最少位数](../09-coding/paper.pdf)<br>[Twelve Bits for Eight Chebyshev Iterates with an Eleven-Cell Offset](../09-coding/README.md) | [码表与环形系统](coding.md) | 1 / 47–49 |
| 10 | [报告时刻怎样改变通信量](../10-ring/paper.pdf)<br>[How the Requested Time Changes the Exact Communication Cost of a Ring Mean](../10-ring/README.md) | [码表与环形系统](coding.md) | 1 / 50–52 |
| 11 | [规则 1665 的有限扰动](../11-packets/paper.pdf)<br>[No Finite Travelling Packets on the All-Two Background of Ternary Rule 1665](../11-packets/README.md) | [码表与环形系统](coding.md) | 1 / 53–58 |
| 12 | [从两端测量整段轨迹的读数门槛](../12-readout/paper.pdf)<br>[The Cost of Reading from Two Ends for Whole-Trajectory Prediction on a Ternary Ring](../12-readout/README.md) | [码表与环形系统](coding.md) | 1 / 59–62 |
| 13 | [编码计算量与最短消息](../13-computation/paper.pdf)<br>[Gate Counts and Message Width for Forecast Encoders](../13-computation/README.md) | [通信、记忆与计算](memory.md) | 1 / 63–67 |
| 14 | [知道总数后还需要观察谁](../14-identities/paper.pdf)<br>[Whom to Observe After Counting Votes? Minimax Forecasting with Bilinear Feedback](../14-identities/README.md) | [群体与观测名单](groups.md) | 1 / 68–71 |
| 15 | [失守日期、最晚干预与最低费](../15-intervention/paper.pdf)<br>[Optimal Recovery and Observation in Weighted Threshold Networks](../15-intervention/README.md) | [不可逆与干预](action.md) | 1 / 72–75 |
| 16 | [一边预报，一边干预](../16-active/paper.pdf)<br>[Forecasting While Intervening in a Delayed Threshold Network](../16-active/README.md) | [不可逆与干预](action.md) | 1 / 76–79 |
| 17 | [双出口预测中多测一位何时有用](../17-split/paper.pdf)<br>[When an Extra Measurement Bit Changes an Exit Decision](../17-split/README.md) | [双出口与噪声](risk.md) | 2 / 5–6 |
| 18 | [短观测窗会把误差放大多少](../18-jets/paper.pdf)<br>[Short-Window Forecast Amplification for Analytic Differential Equations](../18-jets/README.md) | [观测与三体](observe.md) | 2 / 7–11 |
| 19 | [三体预测最少还要加几个读数](../19-sensors/paper.pdf)<br>[How Many Extra Sensors for a Three-Body Range Forecast?](../19-sensors/README.md) | [观测与三体](observe.md) | 2 / 12–17 |
| 20 | [多项式动力学的观测窗口](../20-visibility/paper.pdf)<br>[Observation Windows for Polynomial Dynamics](../20-visibility/README.md) | [观测与三体](observe.md) | 2 / 18–21 |
| 21 | [解码光滑性与最低预测维数](../21-regularity/paper.pdf)<br>[Continuity, Differentiability and the Dimension of Exact Prediction for Power Observations](../21-regularity/README.md) | [观测与三体](observe.md) | 2 / 22–25 |
| 22 | [读数相同，最小同步维数却不同](../22-synchrony/paper.pdf)<br>[Identical Future Observations with Different Minimal Synchronized Dimensions](../22-synchrony/README.md) | [观测与三体](observe.md) | 2 / 26–27 |
| 23 | [自动筛选不受未知输入影响的宏观量](../23-protected/paper.pdf)<br>[Finding Polynomial Observables Protected from Unknown Inputs](../23-protected/README.md) | [观测与三体](observe.md) | 2 / 28–31 |
| 24 | [初始通信和运行记忆的精确交换](../24-rotation/paper.pdf)<br>[One Extra Message Bit Can Save Ten Bits of Running Memory](../24-rotation/README.md) | [通信、记忆与计算](memory.md) | 2 / 32–34 |
| 25 | [混沌读数的三种记忆增长规律](../25-fibonacci/paper.pdf)<br>[Three Growth Laws for the Memory of a Logistic Forecast](../25-fibonacci/README.md) | [通信、记忆与计算](memory.md) | 2 / 35–37 |
| 26 | [预报本身必须是合法轨道的代价](../26-fold/paper.pdf)<br>[The Cost of Requiring a Forecast to Be a True Orbit](../26-fold/README.md) | [通信、记忆与计算](memory.md) | 2 / 38–39 |
| 27 | [环面预报的增长率和精度成本](../27-torus/paper.pdf)<br>[One-Message Prediction on Tori](../27-torus/README.md) | [通信、记忆与计算](memory.md) | 2 / 40–44 |
| 28 | [提前知道局部放大最快的变量能省多少位](../28-coupled/paper.pdf)<br>[When Revealing the Fastest Local Direction Saves No Forecast Bits](../28-coupled/README.md) | [通信、记忆与计算](memory.md) | 2 / 45–47 |
| 29 | [一维可见流的两种长期成本](../29-lineflow/paper.pdf)<br>[Forecasting a One-Dimensional Visible Flow](../29-lineflow/README.md) | [通信、记忆与计算](memory.md) | 2 / 48–52 |
| 30 | [预测精度何时不服从幂律](../30-nonpower/paper.pdf)<br>[Uniform Forecast Accuracy beyond Power Laws](../30-nonpower/README.md) | [扰动、反馈与临界点](dynamics.md) | 2 / 53–57 |
| 31 | [连续偏移下的八步预测](../31-continuous/paper.pdf)<br>[Coding Eight Chebyshev Iterates with a Continuous Common Offset](../31-continuous/README.md) | [码表与环形系统](coding.md) | 2 / 58–61 |
| 32 | [公共偏移让长期预测多花多少位](../32-levels/paper.pdf)<br>[A Quadratic Offset Penalty in Uniform Chebyshev Forecasts](../32-levels/README.md) | [码表与环形系统](coding.md) | 2 / 62–65 |
| 33 | [容差变化时的无穷多个速率平台](../33-plateaux/paper.pdf)<br>[Infinitely Many Constant Rates for a Translated Chebyshev Orbit](../33-plateaux/README.md) | [码表与环形系统](coding.md) | 2 / 66–67 |
| 34 | [用一条消息预测一亿格环的全部未来均值](../34-trajectory/paper.pdf)<br>[One Message for Every Future Mean on a Hundred-Million-Cell Ring](../34-trajectory/README.md) | [码表与环形系统](coding.md) | 2 / 68–73 |
| 35 | [末三次同时选址时的通信门槛](../35-batch/paper.pdf)<br>[Twelve Bits for a Shared Forecast after Twenty Sequential Reads and a Batch of Three](../35-batch/README.md) | [码表与环形系统](coding.md) | 2 / 74–78 |
| 36 | [热传导叠加混沌读数的三种成本](../36-heat/paper.pdf)<br>[Three Information Scales for a Heat Ring with a Chaotic Readout](../36-heat/README.md) | [扰动、反馈与临界点](dynamics.md) | 2 / 79–83 |
| 37 | [微弱双向反馈怎样改变预报成本](../37-flux/paper.pdf)<br>[Two Conservative Couplings of Heat and Chaos](../37-flux/README.md) | [扰动、反馈与临界点](dynamics.md) | 2 / 84–89 |
| 38 | [从多数历史预报未来方向和首次转向](../38-history/paper.pdf)<br>[Five Observations for Majority and First-Reversal Forecasts](../38-history/README.md) | [群体与观测名单](groups.md) | 2 / 90–94 |
| 39 | [非线性反馈下等待多久才能免读](../39-critical/paper.pdf)<br>[Critical Time and Observation Scales for Majority Forecasts with Nonlinear Feedback](../39-critical/README.md) | [群体与观测名单](groups.md) | 2 / 95–100 |
| 40 | [一张观测名单要检验到未来第几步](../40-horizons/paper.pdf)<br>[How Far Ahead Must an Observation List Be Tested?](../40-horizons/README.md) | [群体与观测名单](groups.md) | 2 / 101–105 |
| 41 | [同样只发一位，编码计算量为什么不同](../41-gatecost/paper.pdf)<br>[When a Short Forecast Message Requires Extra Gates](../41-gatecost/README.md) | [通信、记忆与计算](memory.md) | 2 / 106–110 |
| 42 | [耦合反馈的区间边界能否真正达到](../42-paths/paper.pdf)<br>[Sharp Interval Forecasts for Coupled Feedback Systems](../42-paths/README.md) | [扰动、反馈与临界点](dynamics.md) | 2 / 111–114 |
| 43 | [异质平滑反馈的恢复阈值和最少读数](../43-signals/paper.pdf)<br>[Recovery Thresholds and Minimal Readings in Heterogeneous Smooth Feedback](../43-signals/README.md) | [不可逆与干预](action.md) | 2 / 115–118 |
| 44 | [传输滞后何时反而有利于恢复](../44-lag/paper.pdf)<br>[When Transmission Delay Enables Recovery](../44-lag/README.md) | [不可逆与干预](action.md) | 2 / 119–122 |
| 45 | [反复冲击下持续保护需要多少钱](../45-guard/paper.pdf)<br>[Paying for Observations under Repeated Adversarial Shocks](../45-guard/README.md) | [不可逆与干预](action.md) | 2 / 123–126 |
