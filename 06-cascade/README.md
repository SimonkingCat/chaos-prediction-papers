# Exact prediction radii for cooperative networks

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

给出一次初测和持续扰动下的逐时最优误差、最少连续状态维数和全期外包算法。例子中误差峰值在第一步，超过初测与稳态的较大者。

The finite verifier checks the transient peak and an all-time rational enclosure. The autonomous state representation uses exact real coordinates.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
