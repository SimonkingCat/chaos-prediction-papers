# When Revealing the Fastest Local Direction Saves No Forecast Bits

SimonkingCat · 1 January 2027 · AI-assisted research manuscript

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](check.py) · [Log](verification.log)

提前知道局部放大最快的变量能省多少位。四维反馈例在指定容差下预报 1,001 帧恰需 1,336 位。免费告知局部放大最快的变量初值也不节省消息。

The optimal message length is proved on the full cube and separately on every fixed initial feedback slice. A second experiment changes the tolerance on an invariant line.

Run with Python 3.12 and pdfLaTeX. Finite checks supplement the written proofs.

~~~sh
python3 -B check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~
