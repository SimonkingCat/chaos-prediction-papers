# 四个可直接复算的接口

[说明](README.md) · [总入口](../../MODELS.md#exchange)

**一个非线性共享项被不同请求重用。** 在仓库根目录运行

~~~sh
python3 -B models.py reuse --core 60 --counts 1,1,1,1,1,1,1,1 --bits 1 --prep 59
python3 -B models.py reuse --core 60 --counts 100,1 --bits 1 --prep 60
~~~

core 是共用与的原始位数，至少 2。counts 是各请求的正整数次数，每项另有一个独立专用位，与共享结果异或。bits 是缓存位上限，prep 是预处理门上限。允许域的最低要求见[证明](Future.md)。min_paid 是算上预处理费的最优方案，net_saved 是相对独立重算的净节省。min_online 和 gross_saved 对应仅最小化后续总门数。peak_optimum 单独优化最坏一次。priority 从零开始列出按使用次数降序的任务索引，stored_targets 表示命中前几项。prefix 是保留前 prefix_length 位的与，core+targets 保留共用与及部分答案，targets 仅保留若干最终答案。第一个算例净省 413 门，第二个最低总费用 62 门。

**图上相对状态的通信。**

~~~sh
python3 -B models.py exchange --ranks 8,4,2 --inputs 85 --bits 15
~~~

每个顶点由一个每个原始位仅出现一次且均必要的二输入门树计算，各顶点使用互不相交的原始位。输出是图上每条边两端的异或。ranks 列出各连通分量的顶点数减一，inputs 是全部原始位数。bits 限发送位数，另可用 labels 限实际码字和 reads 限读数。默认完整立方体且码字和读取不限。vertex_outputs_for 表示哪些分量全发顶点值，编号从零起。gain_at_cap 相对前一个有效位数，达到可行的最小宽度时为 null。该例最少 74 门，较 14 位省 8 门。无解返回 null。[图模型假设](Structure.md)

**七群体下一步。**

~~~sh
python3 -B models.py forecast7 --before 3 --bits 1
python3 -B models.py forecast7 --bits 2 --closed 1,2
~~~

before 是自适应预读次数上限，bits 是保存的位数。输出 before、bits 是实际所需的最大值，after 为最低最坏剩余读数。附加输入 closed 可对给定初态回放，0 代表全开，或给出一到两个不同的关闭位置，编号从 1 开始。paths 给出实际读取序列，next_open 是预测下一步的开启位置。未给初态时仍返回完整生成树和预测树。闭合指示只用于初始输入。树以开启为左支、关闭为右支。[规则与证书说明](Network.md)

**36 项可能请求，多存一位的收益。**

~~~sh
python3 -B models.py multibit --k 7 --bits 5
~~~

k 为第一块长度，整数且不小于 7。bits 为可用位数，非负整数。online 与 affine 分别给出任意摘要和仿射摘要的最优最坏在线探测数。saved 比无摘要少几次，marginal 是相对少存一位的改善，无前一档时为 null。nonlinear_gain 是同等宽度下相对最佳仿射摘要的改善。bits 为 5 时还列出两套给定策略的制备费和单次总量，break_even_versus_given_affine 给出二者总量持平的调用次数。仅适用于[这族模型](Multibit.md)，单次最坏读取与制备加重复使用分开计量。

四项 Python 接口是 models.multibit(k=7, bits=5)、models.reuse(core, counts, bits, prep)、models.exchange(ranks, inputs, bits, labels=None, reads=None)、models.forecast7(before=3, bits=1, closed=None)。序列参数用整数列表。一般有限真值表可用 [Circuit](Circuits.py) 和 [Transfer](Transfers.py)，例如

~~~python
from supplements.exchange.Circuits import Circuit, constants3
from supplements.exchange.Transfers import Transfer

# 三输入多数决。第 i 位是真值表第 i 行，编码器最多两位。
target = 232
ok = [1 << ((target >> i) & 1) for i in range(8)]
one = Circuit(255, constants3())
assert one.encoder(ok, 2, 2) is None
assert len(one.encoder(ok, 2, 3)["program"]) == 3
# 任意一位消息加后续自适应读。动作掩码 1 是只许答 0，2 是只许答 1。
print(Transfer([ok], constants3()).count(1,2))
~~~

这些接口优化的是定义里的计费量。没有将程序本身的求解时间计为被研究电路的成本。
