# Forecasting while intervening / 边预测边干预

The manuscript gives a delayed seven-site example with exact probe, deadline and recovery tradeoffs. The self-contained verifier replays nine trees on all 29 scenarios, then proves lower bounds by independent searches. Recovery-only checks allow unlimited time and use no scheduled disclosure.

七个群体、两个延迟位的确定性算例中，五次读数要边干预边判断，六次可将最坏费用从 30 降至 18。只求救回时，两次读数足够。代码逐枝回放九棵树，独立搜索下界。只求救回的下界直接搜到共同目标，允许无限等待，不依赖预定日期的信息揭示。

Run / 复算（Python 3.10+）

```sh
python3 -B check.py
pdflatex paper.tex
pdflatex paper.tex
```

AI-assisted research manuscript. These are model-specific results. / AI 辅助研究初稿，数字只适用于文中模型。
