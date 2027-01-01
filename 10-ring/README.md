# 预测时刻与通信成本 / Time-dependent communication costs

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py)

对规则 2025 和 2169，给出一族环长和容差下指定时刻的精确编号数，以及首帧与终局的联合编码公式。一亿格环、均值误差 0.01 时，最少编号数从第 1 帧的 100 降到终局的 26。两帧合报恰需 425 个编号，即 9 位。这个上界只服务指定的两帧。

For both rules the paper gives closed formulas for a prescribed time and for the first and eventual means together. The argument uses explicit attainable sums to prove necessity as well as a quantizer for sufficiency. The all-times problem requires a separate upper bound.

Run `python3 -B check.py` here with assertions enabled. The standard-library checks supplement the general proof. Project sources include the single-time result from round 30 and joint construction in `FUSION.md`.
