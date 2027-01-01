# Three Growth Laws for the Memory of a Logistic Forecast

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

混沌读数的三种记忆增长规律。只改变混沌分量的观测权重，所需状态数可以恒为一、线性增长或精确等于斐波那契数。

At weight one half the distinction between a known baseline and an arbitrarily narrow unknown interval is essential. The verifier checks finite word counts and rational inequalities. The proof covers all horizons.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
