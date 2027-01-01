# Three Information Scales for a Heat Ring with a Chaotic Readout

[Paper](paper.pdf) · [Source](paper.tex) · [Finite checks](check.py)

At diffusive start and window scales, a quartic chaotic readout of amplitude 1/N changes the worst-case message cost dramatically as the requested tolerance crosses its amplitude. At equality the cost is of order (N³ ln N)^(3/5). The continuum comparison uses the step-function initial data corresponding to each ring.

热场在扩散尺度上接近连续热方程，但全窗预报需要多少位仍取决于容差和混沌振幅的相对大小。振幅为 1/N 且容差恰好等于振幅时，所需位数为 (N³ ln N)^(3/5) 量级。结论使用可分解的特定热环方程。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序核对有限样本的坐标恒等式、逆分支与标记计数。临界下界依靠正文的存在性证明。
