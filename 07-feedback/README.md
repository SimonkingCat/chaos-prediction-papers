# Two forecast thresholds / 双重预测临界线

A driven scalar map has a worst-case sign threshold and, under fair independent signs, a separate 99% whole-tail prediction threshold. Integer interval arithmetic certifies the latter inside (0.005563540, 0.005563541). The analytic proof gives logarithmic delays on approach.

最坏情形的转负临界线与 99% 概率覆盖整个未来的起报临界线不同。代码用整数区间外包和 44 层前缀计数核实第二条临界线。两条临界线附近的延迟由正文证明。数字依赖给定模型和噪声假设。

Run / 复算（Python 3.10+）

```sh
python3 -B check.py
pdflatex paper.tex
pdflatex paper.tex
```

AI-assisted research manuscript. / AI 辅助研究初稿。
