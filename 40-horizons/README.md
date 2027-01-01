# How Far Ahead Must an Observation List Be Tested?

[Paper](paper.pdf) · [Source](paper.tex) · [Exact checks](check.py)

The earliest appearances of minimal conflicts determine the shortest simultaneous forecast test for all fixed lists. In a five-voter example two exact perturbation radii distinguish a universal one-read guarantee from the existence of a zero-read mechanism. The transition matrix is known.

所有固定观察名单要统一检查到未来第几步？最小冲突集合首次出现的时间给出精确答案。五人例子区分了单人名单普遍有效和只看总数首次可能有效的两个半径。另有前三步都通过、第四步才失败的例子。模型按已知机制计算期望。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序核验五人模型的有理数界和三组完整枚举。一般马尔可夫核的证明见正文。
