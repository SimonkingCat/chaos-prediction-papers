# Sharp small-noise constants for a two-exit map

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

双出口四进制模型中，只测一次，完整带噪读数的最小错判率与噪声半宽的平方根同阶。归一化系数的聚点填满整个区间。有理半宽可用递推精确计算。

We derive exact Bayes risk by comparing two translated Cantor sets. The small-noise coefficients recur and the sharp envelope survives sufficiently fine quantization.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
