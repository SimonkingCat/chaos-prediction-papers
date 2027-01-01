# How many observations predict Newtonian three-body distances?

**SimonkingCat · 2027-01-01 · Research manuscript v1**

[Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [中文证明](CoreAudit.md) · [潮汐读数](Tidal.md) · [文献对照](Related.md) · [Verification log](verification.log)

A frame measures all three ranges at once. The extra scalar is an idealized projection of external field derivatives. We work on a compact short-time tube away from collision with fixed positive masses.

| 观测方式 | 精确预报的充分次数 | 少一次时能证明什么 |
|---|---:|---|
| 平面，只测三边 | 4 | 任意三个预定日期都可能漏掉不同的最近距离 |
| 空间，只测三边 | 6 | 至少两颗等质量时，任意五个预定日期都可能漏掉不同的带标号路径 |
| 空间，额外接收论文规定的一个潮汐标量 | 3 | 即使边读边选日期，两次也可能漏掉不同的最近距离 |

过去观测时长为 $h$，向前预报时长为 $T$，$0<h\le T$ 且二者充分小。测距误差每项至多为 $\varepsilon$。高精度区 $\varepsilon\le h^k$ 内，最优最坏误差阶为 $\varepsilon(T/h)^k$。平面取 $k=3$，空间取 $k=5$，空间加同精度指定潮汐读数取 $k=2$。次数只统计下游同步测距，另需获得并校准引力势二、三阶空间导数。公式没有给出通用天数。

编码器先读完精确初态，只需向接收方交代一条指定边未来怎样变化，连续编码仍至少需要平面七个、空间九个实数。论文第 7 节另给定长比特数的短时规律。经典约化的变量数已有文献依据。

## Reproduce

Use Python 3.12 with SymPy 1.14.0 and Lean 4.33.1. LEAN may specify the compiler path.

~~~sh
python3 -B verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

[rank_check.py](rank_check.py) compares two independent rational rank calculations. [core_check.py](core_check.py) checks the separating families from the Cartesian equations. [tidal_check.py](tidal_check.py) expands the potential on rational data. [Core.lean](Core.lean) and [Tidal.lean](Tidal.lean) check eight algebraic and discrete statements. Analytic and topological proofs are in the text. AI assisted with derivations, drafting and code.
