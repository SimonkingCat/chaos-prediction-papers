# When an Extra Measurement Bit Changes an Exit Decision

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

双出口预测中多测一位何时有用。对齐刻度时，错判率每隔一位才下降。在指定含噪父格内，刻度平移超过半个细格后，平分才有收益。

This analysis uses one noisy report and a nested pair of partitions. It isolates the exact gain at one central parent. It does not assert a universal threshold for every cell.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
