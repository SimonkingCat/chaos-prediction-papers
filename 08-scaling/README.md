# Majority Forecasts with Identical Proper Marginals and Different Memory Scales

[Manuscript](paper.tex) · [Exact check](check.py)

Two positive kernels can agree on every proper one-step marginal at each state, while one requires no initial observations and the other requires all of them. Both have the same cubic mean. This comparison concerns one-step conditional data. It makes no assertion that their observed histories coincide.

两个严格正的转移核可以在每个状态下给出相同的下一期任意少一人联合分布和相同的三次反馈均值。到了第 513 步，一个模型可以完全不读初态，另一个需要读全 513 人。跨时刻的观测不在等价条件中。

Run `python3 -B check.py` for exact count-row tests at two smaller odd sizes and four rational crossing checks at 513. Compile `paper.tex` twice with pdfLaTeX. 一般结论由正文证明，程序只核对所列参数。
