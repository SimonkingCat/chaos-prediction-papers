# When a Short Forecast Message Requires Extra Gates

[Paper](paper.pdf) · [Source](paper.tex) · [Exact checks](check.py)

Forecast pairs separated on entire weight layers force extra binary gates even with free decoding. A scalar stochastic reset example admits one-bit error 3/16 exactly from gate n+1 onward. The paper distinguishes the classical gate-elimination argument from its use in this forecast model.

预测任务即使读取量相同、消息都只需一位，也可能需要不同门数。本文研究何时不能只靠每门省一位来压缩，并整理一个精确例子。模型允许任意二输入布尔门和免费解码。示例的误差在第 n+1 门由 3/8 降到 3/16。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice with pdfLaTeX. 程序枚举四图案、三位多数及有限规模编码，任意规模下界见正文。
