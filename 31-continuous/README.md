# 连续偏移下的八列联合编码 / Continuous-offset coding

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py) · [核验记录 / Verification](verification.log)

两个实数在整个正方形上独立取值。发送者一次发信，接收者同时预测第四切比雪夫多项式的起点与后七次迭代，加上相同偏移。每列容差 0.5 时，本文的两份证书分别证明至少要 2,959 行、7,337 行足够。最短消息为 12 位或 13 位。12 位是否足够仍未判定。

Both the common offset and the initial condition range over the full interval. Weighted cliques give the lower bound, while inverse intervals and a correction for one exceptional column give the upper bound. A separate certificate shows that the minimum error at 4,096 rows is strictly above 0.457592778995. These bounds describe the constructions verified here.

Run `python3 -B check.py` in this directory with [points.txt](points.txt) and [chain.txt](chain.txt). The standard-library verifier generates the upper table, checks the shift inequalities and recalculates the two finite obstructions.
