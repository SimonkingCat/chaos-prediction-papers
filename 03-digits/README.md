# 例外噪声下的网格细分收益 / Grid refinement at exceptional noise widths

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [精确复核 / Checker](check.py)

固定噪声，平分测量网格，能减少多少出口误判？本文只研究两个平移康托集相交的例外噪声。对于其中的有理半宽，四进制余量给出完整分类。半宽 1/8 时充分细后收益为零，1/10 出现对数修正，1/30 和 1/126 分别给出 7/4 和 5/3 次幂。另有一个无理半宽不具有单一指数。结果对已知且均匀随机的网格原点取平均，不保证每一种固定对齐方式都获益。

For a fixed uniform noise law, the paper classifies the excess risk and the gain from a single bisection on the exceptional difference set. The classification is exhaustive for rational displacements within that set. A sparse irrational displacement has distinct lower and upper exponents. These are averages over a known random grid origin.

Run `python3 -B check.py` here using the standard library. The checker compares 112 rational, fixed-origin refinement identities against direct integration and checks six representative noise widths. The limiting estimates use written proofs.
