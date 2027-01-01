# Estimating the gain from a finer observation / 有限位谱熵与预测收益

Three spectral entropies recover the improvement in binary classification accuracy from bisecting observation cells. The paper proves different sharp rates for arbitrary tables and for balanced exit rules with a known noisy instrument and an unknown grid phase.

文中证明三项谱熵如何反演一次观测细分带来的总体准确率增量。一般概率表的最坏估计误差为 $\Theta(2^{-B/2})$，满足文中条件的平衡双出口模型遍历已知仪器时为 $\Theta_g(2^{-B/2}/\sqrt B)$。下界允许不同精度采用不同仪器。脚本以有理数区间核实四组实际网格碰撞。

Run / 复算（Python 3.10+）

```sh
python3 -B check.py
pdflatex paper.tex
pdflatex paper.tex
```

AI-assisted research manuscript. / AI 辅助研究初稿。
