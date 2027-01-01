# Infinitely Many Constant Rates for a Translated Chebyshev Orbit

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

容差变化时的无穷多个速率平台。误差略低于一半时，预测所需的每步位数在无穷多个区间内恒定。误差 0.455 对应每步约 1.14115 位。

The two coding rules have the same limiting rate on the stated open intervals. The intervals are sufficient and may have nonmaximal endpoints.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
