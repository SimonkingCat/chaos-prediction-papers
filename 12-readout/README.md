# 两端观测的精确成本 / Exact costs of endpoint observations

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py)

161 格环中，每一步均值都要命中，且消亡和存活两类条件命中率各不少于 1%。限定从剩余普通格的两端选址，允许按回复改变读址，恰需 23 读。固定地址也能做到。预定左 11 格、右 12 格，不读取决定生死的格子，存活命中至少达到要求时，固定选址的最优消亡命中数为 6,376,226,802。每类分母为 549,755,813,888。此处允许发送全部 23 个二元回复。

The sharp threshold is 23 reads for endpoint queries. For fixed addresses and a one-percent survival requirement, the best extinction score at that depth is 6,376,226,802. The paper also computes exact adaptive endpoint optima for extinction alone. It does not certify the unrestricted interior-query lower bound or minimize message width.

Run `python3 -B check.py` here with assertions enabled. No external data or packages are needed. The endpoint recurrence in `inward51.py` and round 53 provide project context. The balanced policy here optimizes the row at each leaf. Its 6,566,881,978 hits exceed the 6,491,384,524 guaranteed by the particular three bands used in that round.
