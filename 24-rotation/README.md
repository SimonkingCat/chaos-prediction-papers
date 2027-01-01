# One Extra Message Bit Can Save Ten Bits of Running Memory

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

初始通信和运行记忆的精确交换。百万次无时钟相位预报中，初始消息从 3 位增至 4 位，最少运行记忆从 23 位降至 13 位。

The sender knows the initial phase. We count all states of a clock-free autonomous receiver. The integer computation verifies the three lower exclusions and three cyclic constructions.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
