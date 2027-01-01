# 机器证明的实际范围

[第 87 轮](README.md) · [检查程序](verify87.py) · [逐条依赖清单](lean.log) · [复算记录](replay.log)

使用 Lean 4.33.1，三个独立文件只导入 Std。每次在空临时目录编译，警告视作错误。脚本按源码顺序逐一核查 71 条定理声明，含辅助引理。所列基础依赖限于 propext、Classical.choice、Quot.sound。三条研究原则作为模型定义、可检查假设和单独证明的恒等式进入本轮，无需新增 Lean 公理。

## 逐项对应

| 文件 | 声明 | 已进入 Lean 的内容 |
|---|---:|---|
| [Cache87.lean](Cache87.lean) | 35 | 布尔导线、免费常量和反相、任意二输入门、缓存内联、逐任务上界与最优分段充要条件、重复调用的总界与等号。单比特任务从一位到两位精确少一门或已经零门。一般解码再编码的统一常数判据 |
| [Online87.lean](Online87.lean) | 28 | 实际自适应探测树与递归判据等价，困难集合对偶，消息可行性、有限极小困难集、分组覆盖、给定节省量的充要条件、预处理的组合上界和已知请求下的分段等号 |
| [Rigidity87.lean](Rigidity87.lean) | 8 | 满射目标占满有限容量时，同一答案对应同一消息。合法拼接反例排除局部输出。连通计数下界及图分量任意子列到最大前缀的排序不等式 |

- Cache87.Build 的最后参数是门数上限。Solve 允许达到一组符合目标的输出线。每个请求拿到同一批导线，不能按导线的实际值免费更换电路。ledger_saturated 形式化了达到总上界的充要条件。重复次数通过列表中重复出现的请求表示。exact_ceiling 将任意给定的加性上限与独立输入上的再编码能力等同。渐近常数仍需书面计数。
- Online87.factor 与 optimal_preprocess 在一个**提前知道的固定任务**下使用相同的自适应探测族。无消息深度 $D$，允许预先探测 $k$ 次并传 $k$ 位，最少剩余探测为 $(D-k)_+$。截取最优树前 $k$ 层，提前到叶的路径补零，后续根据这串分支记录继续。拼接两段树给出反向界。未来任务编号未知、发不到 $k$ 位、只能选固定传感器时不能直接套用。
- Rigidity87.connected_cost 接受从电路到分量的边数关系和分割见证作为前提。graph_bound 接受横截计数的四个数值前提，证明任意分量数的排序结果。没有将一般布尔电路到这些前提的整个归约交给 Lean。

## 其他证据

[结构界与图公式](Structure.md)、[相关横截与指数阶](Limits.md)、[加权共用项](Future.md)、[字符展开与行列式](Transfers.md)含书面证明。GraphAudit 独立算外部效果分类和具体门树，audit87 与 Independent87 逐例比对两种真值表算法，Transfers 对小模型直接核验行列式。七群体是给定更新、初态及费用定义下的[有限计算证书](Network.md)。它们没有全部转为 Lean。

复算命令在公开库根目录运行，Python 3.10 以上，不带优化开关。

~~~sh
python3 -B supplements/exchange/run.py --python-only
LEAN=/path/to/lean python3 -B supplements/exchange/run.py
LEAN=/path/to/lean python3 -B supplements/exchange/run.py --originals
~~~

最后一项还检查第 81 至 86 轮与五篇干预原稿。历史检查需要 C++17。数字 87 为研究轮次，未调整原 45 篇论文编号。
