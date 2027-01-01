# Observation Windows for Polynomial Dynamics

Generic rank is reached within n blocks even for singular polynomial updates. A separate pair-state ideal certifies exact agreement of trajectories and their first variations. The two lengths can differ. The article also gives a quantitative continuous-encoding obstruction.

Run `python3 -B check.py` with SymPy (tested with 1.14) for the exact symbolic examples. The general arguments are in paper.pdf. Compile paper.tex twice with pdfLaTeX.

## 多项式动力系统的观测窗口

即便更新把开集压到低维集合，前 n 组观测也足以确定一般微分秩。双状态理想另行判定两条输出序列和各点的一阶不可见方向。两个窗口的长度可以不同。文中还给出连续低维编码的误差下界。

安装 SymPy 后运行 `python3 -B check.py` 核验符号算例。一般证明见 paper.pdf，paper.tex 可用 pdfLaTeX 编译两次。
