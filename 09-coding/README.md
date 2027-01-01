# 十一格偏移的八列联合编码 / Eight-column coding with an eleven-cell offset

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py)

规则 2061 的十一格终态给出 21 个可能偏移。报告切比雪夫轨道的起点和后七次迭代，每列误差至多 0.5，恰需 12 位。最少行数仍在 2,221 至 4,096 之间。这张指定表在连续偏移上的最坏误差为 13/22，连续偏移可否换表后达到 12 位仍待判定。

The fixed-length cost is exactly 12 bits. The proof combines a continuum cover with a lower bound that rules out joint assignments to existing rows. This particular table has worst error 13/22 on continuous offsets. The optimal continuous-offset code remains open.

Run `python3 -B check.py` here with assertions enabled. The two data files reproduce numerical certificates from the same project's December 2026 archives. [table.txt](table.txt) contains the 4,096 integer rows from the original encoder `P2-11-12bit.py`. [witnesses.txt](witnesses.txt) is the member `P2-Global-11/chain11.txt` of the original certificate archive. The checker requires only the local copies and the Python standard library.
