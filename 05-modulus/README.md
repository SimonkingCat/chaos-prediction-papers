# Local disagreement and prediction risk

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

从初态平移后目标变化的平均值估计最小预测误差，给出多状态退出图在幂次相同时出现对数因子的规则。

The comparison is uniform over measurable targets with bounded image. The graph theorem assumes pure outer intervals and a finite family of exit states.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
