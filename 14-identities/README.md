# Whom to Observe After Counting Votes?

[Manuscript](paper.tex) · [Exact check](check.py)

For bilinear common-response updates, a budget-dependent ranking gives the exact all-horizon minimax error even with adaptive deterministic queries. The free total is known at prediction time and the guarantee ranges over all totals. The target is the expected fraction of positive ballots.

在共同概率按双线性规则更新的模型中，先知道总票数，再看哪些人的票？按预算重新打分即可求出全未来期望比例的最优误差。最坏情形下，逐次决定看谁也不能改进。新增一个名额可以导致整张最优名单换人。

Run `python3 -B check.py` with Python 3.10 or later. It compares the formula with exhaustive labelled fixed lists, deterministic adaptive trees and permutations on small instances. The uniform result uses the paper’s proof. Compile `paper.tex` twice with pdfLaTeX.

复算枚举小规模的固定名单、决策树及全预算排序。一般性结论见正文证明。
