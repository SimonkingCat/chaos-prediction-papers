# No Finite Travelling Packets on the All-Two Background of Ternary Rule 1665

[Manuscript](paper.tex) · [Complete finite checks](check.py)

This article presents the existing displacement, shortening and fixed-boundary arguments for rule 1665. A nonempty localized defect on the all-two infinite line can never return to its initial shape, even after translation. The ring result is a necessary bound on the peak deficit in a nonstationary cycle. The paper does not rely on a classification of ring cycles.

三态规则 1665 的全 2 整数线上，非空有限扰动不可能在正时间后恢复原形，即使允许整体平移。本文整理已有的位移势、缩短引理和固定边界证明，并据此给出非固定周期的环长与峰值缺额关系。证明不依赖有限环的完整分类。

Run `python3 -B check.py` with Python 3.10 or later and a C++17 compiler named `c++`. The script combines the existing local collision, prefix-machine and cursor checks in one file. It builds the embedded C++ verifier in a temporary directory. No downloads or external data are needed. Compile `paper.tex` twice with pdfLaTeX.

程序复算有限证书，包括 15 格位移图中的 23,919,219 条边、缩短后缀的局部比较和前缀机第 25、26 层完整表的一致性。任意宽度、任意时间的推广见正文。
