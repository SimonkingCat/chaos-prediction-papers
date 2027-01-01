# 一条消息预测全部未来均值 / One message for every future mean

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py) · [核验记录 / Verification](verification.log)

固定规则 2025 或 2169，发送者看完一亿格初态后只发送一次。接收者随后任意指定正整数时刻，要求每帧均值绝对误差至多 0.01。本文独立核验至少需要 84 位、399 位足够。精确最优值仍未确定。下界通过不同消亡时刻的真实环分离，编码上界利用两种单调统计量。

The same address must support all positive times. The verified construction gives 84 necessary and 399 sufficient bits for this ring and tolerance. Costs of observing and simulating the initial state are separate. The gap between these bounds is open.

Run `python3 -B check.py` in this directory with Python 3 and NumPy. The program needs [tiers.txt](tiers.txt) and [seeds.txt](seeds.txt). It uses Python integers in object arrays for the large recurrence. The verification includes local potential inequalities, 182 counting tables, selected direct sums, and exact message capacity calculations.
