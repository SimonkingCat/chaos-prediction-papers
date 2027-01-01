# The Cost of Requiring a Forecast to Be a True Orbit

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

要求预报本身是合法轨道的代价。只观察圆周平方映射的实部。在指定的粗容差区间内，要求预报遵循原方程会让每步最低成本严格上升。

Uniform error on the entire time window. The strict gap is proved only near tolerance one. The code checks the phase reconstruction and the combinatorial counts.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
