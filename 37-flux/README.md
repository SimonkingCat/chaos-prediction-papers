# Two Conservative Couplings of Heat and Chaos

[Paper](paper.pdf) · [Source](paper.tex) · [Finite checks](check.py)

At the chaotic amplitude, modulating a symmetric conductance yields sublinear bit growth on each fixed ring. A different, conservative source of arbitrarily small positive strength δ can force a positive bit rate even at tolerance η + δ/4. The exact transition in the intermediate tolerance band is unresolved.

两个双向耦合模型都守恒热量。只改变边的导热系数时，固定环上容差等于混沌振幅，位数随窗口次线性增长。另一种守恒源项可以从均匀温度产生空间差异，即使强度 δ 很小，在容差 η + δ/4 处也需要正的信息率。结论限于文中指定的离散方程。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序精确核对核范数、带符号热增益、有限排程和位数示例。轨道存在性和渐近结论见正文证明。
