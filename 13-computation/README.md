# Gate Counts and Message Width for Forecast Encoders

[Manuscript](paper.tex) · [Exact check](check.py)

A two-way reduction with matching cost and savings fixes the entire encoder width curve from the residual problem. The greatest reduction size is additive in any certified first step. A stochastic reset family shows the limits of this method.

编码器可使用任意二输入布尔门，解码免费。若正向门数与反向可消去的成本匹配，就能从剩余任务还原整条最小消息宽度曲线。任何通过核验的第一步都不损失最大可消去规模。随机归零例子说明该判据不能解释全部压缩。

Run `python3 -B check.py` to enumerate small graphs, self-maps and truth tables and to check finite reset examples. Compile `paper.tex` twice with pdfLaTeX. 程序为有限实例提供独立枚举，任意规模结论见正文。
