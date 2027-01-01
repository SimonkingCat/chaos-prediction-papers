# Critical Time and Observation Scales for Majority Forecasts with Nonlinear Feedback

[Paper](paper.pdf) · [Source](paper.tex) · [Rational checks](check.py)

For independent binomial updating, the minimum error after a fixed number of individual sign queries is an exact central probability difference. With relative restoring loss comparable to a power, the paper derives the critical waiting scale and the cost of leaving one sign unread, with bounds on both sides of the critical band. It concerns conditional majority probabilities, with unrestricted decoding.

条件独立更新时，读完部分成员的初始方向，最坏预测误差由一个中央概率差决定。临界带内，三次、五次、七次反馈在固定误差下允许完全免读的等待时间指数分别为 1/2、2/3、3/4。结论限定为文中的反馈形状与独立性条件。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序逐项精确检查小规模恒等式和测试函数界，跨规模估计见正文证明。
