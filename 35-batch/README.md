# 末三次同时选址的通信门槛 / The cost of a shared table with a final batch

[论文 / Paper](paper.pdf) · [LaTeX](paper.tex) · [整数复核 / Checker](check.py) · [核验记录 / Verification](verification.log)

161 格环的前 20 次观测从已知展开槽数较少的一端读取，平手选左。剩余三个地址可按这些回复决定，但三格要在看见它们的值之前一起选定。要求两类各有至少 1% 初态在整段 161 帧内都命中。最短消息恰为 12 位。11 位的消亡命中上界离达标还差 54,132,016 个初态。这个下界没有覆盖任意逐次改址。

For the specified twenty sequential reads and final batch of three, 2,119 rows are necessary and 4,096 suffice. A single table attains 5,499,771,874 extinction hits and 9,583,291,364 persistence hits out of 549,755,813,888 inputs per class. The protocol never observes the class key. The result concerns message width under this restriction.

Run `python3 -B check.py` in this directory with Python 3.10 or newer and a GNU-compatible C++17 compiler available as `c++`. Keep assertions enabled. This full replay builds the enumerators in a temporary directory and can take several minutes.

The replay regenerates suffix profiles with [frontier.cpp](frontier.cpp), computes leaf capacities with [capacity.cpp](capacity.cpp), and scores prices with [price.cpp](price.cpp) and [prices.b64](prices.b64). It reconstructs the protocol with [construct.cpp](construct.cpp), [bands54.txt](bands54.txt), and [batch57.txt](batch57.txt). No downloads are required.
