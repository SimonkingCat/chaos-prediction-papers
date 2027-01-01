# Continuity, Differentiability and the Dimension of Exact Prediction for Power Observations

A signed polynomial shift can require an additional real coordinate when the decoder must be differentiable. For even powers a sign-flip criterion decides whether continuity alone forces that coordinate. Assumptions include the whole signed scale axis and exact reconstruction.

Run `python3 -B check.py` with SymPy (tested with 1.14) to verify the finite polynomial examples. The topological proofs are in paper.pdf. Compile paper.tex twice with pdfLaTeX.

## 连续性、可微性与幂次观测的精确预测维数

对带符号尺度的多项式移位系统，要求联合解码器可微可能需要额外一个实坐标。偶数幂情形下，可用坐标翻转判据判断仅要求连续编码时是否也需多一维。结论依赖允许正负尺度和零层，并要求精确预测。

安装 SymPy 后运行 `python3 -B check.py` 核验有限多项式算例。拓扑证明见 paper.pdf，paper.tex 可用 pdfLaTeX 编译两次。
