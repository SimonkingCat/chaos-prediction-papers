# Five Observations for Majority and First-Reversal Forecasts

[Paper](paper.pdf) · [Source](paper.tex) · [Exact check](check.py)

For the specified nine-sign process, eight recorded post-update majorities allow all future majority probabilities and cumulative first-reversal probabilities to be forecast within 0.01 using five history queries and twelve messages. The guarantee covers any hidden starting count. It concerns probability estimates and does not imply 99% realized accuracy.

在文中指定的九人模型里，积累八次更新后的多数方向，查其中五个位置并发送十二种消息之一，即可使任意未来时刻的多数概率和累计首次转向概率误差都不超过 0.01。两项预算分别最优。概率误差与实际猜中率不同。

Run `python3 -B check.py` with Python 3.10 or later and assertions enabled. Compile `paper.tex` twice using pdfLaTeX. 程序核验有限表格、区间与分离证据。向任意时长的推广见正文。
