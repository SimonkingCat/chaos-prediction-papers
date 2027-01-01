# A Quadratic Offset Penalty in Uniform Chebyshev Forecasts

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

公共偏移让长期预测多花多少位。误差为一半时，连续偏移多花约两倍时间长度的对数位。近最优表中有固定比例的行必须用到第三个值。

Uniform constants control a finite offset grid and its continuum limit. The proof accounts for reuse of one row across many offsets. No eight-step optimum is asserted.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
