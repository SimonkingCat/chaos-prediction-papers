# Forecasting a One-Dimensional Visible Flow

[Paper](paper.pdf) · [Source](paper.tex) · [Finite checks](check.py) · [Log](verification.log)

In a compact invariant semialgebraic domain, a polynomial flow with an output-derivative image of dimension at most one needs either boundedly many messages or order 1 + T messages for a fixed positive tolerance over [0,T]. At equality the decision depends on how the output approaches its limiting values. Two readouts of one logistic flow illustrate both outcomes.

多项式流的可见状态至多一维时，在文中给定的紧致前向不变半代数初态域上，固定正容差的全窗预报只需有界位数，或需要 log₂(1+T) 加有界项。判定临界等号要检查弧内的单侧邻域。相同的逻辑斯蒂方程换一个读数，两种结论都能出现。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序用有理数核对两个算例、临界点两侧的测试与 501 条消息的下界。一般分类与判定算法由正文证明，脚本不执行任意高维三角剖分。
