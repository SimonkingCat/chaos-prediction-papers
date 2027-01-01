# How Many Extra Sensors for a Three-Body Range Forecast? / 三体测距预测最少加几个传感量

For spatial Newtonian triples, the existing record comprises three labelled ranges. This article optimizes additional one-time Lipschitz scalar readings across all precisions. The minimum counts for amplification exponents 5, 2, 1, 0 are 0, 1, 4, 7 with collinearity allowed and 0, 1, 3, 6 with the stated area margin. The alert-curve result fixes a short future duration. The zero-budget theorem is taken from article 01. The standalone script checks the menu and local algebra, including two rational rank certificates.

三维牛顿三体已给三条带标号测距记录，额外观测是一次性、利普希茨常数统一受限的实标量。将放大指数限制到 5、2、1、0 时，允许共线需最少 0、1、4、7 个，在规定面积余量下需 0、1、3、6 个。最近距离预警曲线的结论固定一个短未来窗。零附加预算使用第 01 篇定理。独立脚本复核方案表、局部代数与两项有理数秩证据。

Run / 复算（Python 3.10+）

```sh
python3 -B check.py
pdflatex paper.tex
pdflatex paper.tex
```

AI-assisted research manuscript. / AI 辅助研究初稿。
