# 检索、计算与复核

[首页](README.md) · [论文索引](guide/README.md) · [研究补篇](supplements/README.md) · [模型参数](MODELS.md) · [适用范围与勘误](REVIEW.md)

所有命令从仓库根目录运行。建议使用 Python 3.12，保持断言开启。检索、模型接口及补篇的纯 Python 检查只需标准库。

## 快速开始

| 任务 | 命令 | 结果 |
|---|---|---|
| 复核最新一轮 | `python3 -B papers.py latest --verify --python-only` | [补篇索引](supplements/README.md) |
| 三体还能等多久 | `python3 -B models.py horizon --budget 7 --tolerance 0.00044` | [预测和行动](supplements/horizon/Newton.md) |
| 已知预测期限，反推最低费用 | `python3 -B models.py inverse --horizon 0.010` | [反推范围](supplements/horizon/Inverse.md) |
| 混沌中多等一步的代价 | `python3 -B models.py fold --budget 1/50` | [四次映射](supplements/horizon/Fold.md) |

去掉 `--python-only` 可执行该轮的完整复核。用 `r93` 等轮次号替换 `latest` 可固定复核版本。各轮的环境和证明范围见补篇正文。

<details>
<summary>更多任务与命令（第 81–92 轮）</summary>

| 任务 | 命令 | 结果 |
|---|---|---|
| 整球变长码和三项核心方向 | `python3 -B papers.py ATC` | [行列式核验](supplements/mixed/ATC.md) · [已排除的组合](supplements/mixed/README.md) |
| 十二条请求能否靠非线性降至三读 | `python3 -B models.py core12` | [分组证书](supplements/exchange92/Twelve.md) |
| 三条历史如何轮换记忆 | `python3 -B models.py clock3 --horizon 100` | [前缀费用](supplements/exchange92/Three.md) |
| 读写同价，完整时钟能省多少 | `python3 -B models.py price7 --period full` | [时钟定价](supplements/pricing/Clock.md) |
| 改写率有硬上限 | `python3 -B models.py limit7 --beta 3/4` | [最优读率](supplements/pricing/Lower.md) |
| 检验指定的两位摘要 | `python3 -B models.py tree9 --help` | [固定划分](supplements/pricing/Nine.md) |
| 两位摘要与九位原始数据 | `python3 -B models.py core9 --masks 15,496,126,511` | [三读构造](supplements/lifetime/Core.md) |
| 七群体全程最多写几次 | `python3 -B models.py lifetime7 --menu single --labels 6` | [下界与轨道](supplements/lifetime/Budget.md) |
| 平均趋零与全程有界 | `python3 -B models.py clock10 --horizon 100` | [时钟定价](supplements/lifetime/Rate.md) |
| 少量请求的最优读取 | `python3 -B models.py few --masks 7,56,448,511` | [小请求族定理](supplements/renewal/Few.md) |
| 相关更新与反复关停 | `python3 -B models.py shock7 --masks 1,4,8` | [三期模型与关停接口](MODELS.md#renewal) |
| 非线性摘要的最小宽度 | `python3 -B models.py gap --bits 4 --independent` | [两位门槛与独立例子](supplements/frontiers/README.md) |
| 长期刷新与改写费用 | `python3 -B models.py refresh` | [刷新计划和七群体回放](MODELS.md#refresh) |
| 一位信息与计算节省 | `python3 -B models.py forecast7 --before 3 --bits 1` | [第 87 轮](supplements/exchange/README.md) · [四项接口](MODELS.md#exchange) |
| 多位信息、相关探测与非线性摘要 | `python3 -B models.py multibit --k 7 --bits 5` | [严格分离](supplements/exchange/Multibit.md) · [预读和存储](supplements/exchange/Layers.md) |
| 联合预算和预测精度 | `python3 -B models.py joint --g 1 --b 2 --gate 1/4 --bit 1/3` | [第 86 轮](supplements/unified/README.md) · [重放核验](supplements/unified/replay.log) |
| 查最新研究 | `python3 -B papers.py latest` | 最近一轮的补篇入口 |
| 传完消息的最低救援费 | `python3 -B models.py serial --mode prefix --latency 1/3` | [码表、动作和费用](MODELS.md#serial) |
| 三维方向与相关误差 | `python3 -B papers.py r83` | [读数规则与共同方向](MODELS.md#direction) |
| 三体最晚行动 | `python3 -B models.py three-body --budget 8` | 相容初态范围、最低档和期限区间 |
| 找干预论文 | `python3 -B papers.py action` | 第 15、16、43、44、45 篇的结论和路径 |
| 运行单篇程序 | `python3 -B papers.py 19 --verify` | 复核三体预测需要的附加观测 |
| 修改模型参数 | `python3 -B models.py exit 6` | 无噪声、对齐测量时最小错判率为 1/16 |
| 复算预测与干预、三体解析重建 | `python3 -B supplements/decision/run.py --python-only` | 第 81 轮补篇的计算记录 |
| 复算初态有误差的三体问题 | `python3 -B supplements/uncertainty/run.py --python-only` | 第 82 轮补篇的计算记录 |
| 检查目录和文件完整性 | `python3 -B papers.py --check` | 分支归属、自动生成的导读、必要附件及文件散列 |

程序仅核对文中指定的算例、恒等式或有限证书。一般证明见正文，Lean 核验范围见各补篇。

</details>

## 复核早期补篇和接口

第一条重跑第 81–85 轮及五篇干预原稿。需要 Lean 4.33.1 和 C++17，可用环境变量 `LEAN` 和 `CXX` 指定编译器路径。第二条只运行第 85 轮纯 Python 检查，跳过 Lean 以及两条和三条短码的枚举。

```sh
python3 -B supplements/mixed/run.py --originals
python3 -B supplements/mixed/run.py --python-only
python3 -B -m unittest -v test_papers test_models
```

[第 85 轮整球前缀码](supplements/mixed/README.md) · [第 84 轮变长消息](supplements/frontier/README.md) · [第 83 轮方向误差](supplements/direction/README.md) · [第 81 轮复算记录](supplements/replay.log) · [第 82 轮初态误差](supplements/uncertainty/README.md)

## 按编号、分支或关键词检索

```sh
python3 -B papers.py
python3 -B papers.py 三体
python3 -B papers.py action --json
python3 -B papers.py r82 --json
```

无参数列出七个分支及阅读顺序。论文用数字编号，研究轮次加 `r` 前缀。关键词先查中英文题名、文件夹名和中文概述，无直接命中时再查分支标签。文本检索还会显示相关补篇。要导出 JSON，常规检索只返回编号论文，补篇请单独用 `r` 加轮次号或 `latest` 查询。

[catalog.json](catalog.json) 版本 1 用 `topics` 记录分支的输入、输出、边界、待核问题、相关分支及论文顺序。每篇只归一支。顶层 `supplements` 记录补篇的入口、关键词和核验文件。顶层 `papers` 记录题名、目录、册、页码和依赖。检索结果另含分支名和脚本名。

```python
from papers import search
from models import aligned_exit

paper = search("17")["17"]
print(paper["folder"], paper["check"], paper["topic"])
print(aligned_exit(6)["min_error"])  # 1/16
```

读数、消息位数、运行记忆与干预费分别计量。第 15 篇的共同加权输入和第 16 篇的异质延迟网络须按各自的时间、观测与动作规则计费。

## 单篇复核环境

`编号 --verify` 从该篇目录运行原程序，保留已发布的 `verification.log`。程序失败时返回非零状态。第 35 篇的两项枚举并行运行，进度行顺序可能变化，核对时看各行计数和最终结论。

| 编号 | 除 Python 3.12 外所需环境 |
|---|---|
| 01 | SymPy 1.14.0、Lean 4.33.1 |
| 20、21、23 | SymPy 1.14.0 |
| 34 | NumPy 2.3.5 |
| 35 | 可按 `c++` 调用的 GNU 兼容 C++17 编译器，完整重放可能需要几分钟 |
| 其他 | Python 标准库 |

<details>
<summary>维护论文、导读与校验值</summary>

1. 保留既有编号和地址。新论文目录包含英文正文 `paper.pdf`、`paper.tex`、双语说明 `README.md`、复核脚本 `check.py` 和输出 `verification.log`。原有第 01 篇使用 `verify.py`。勘误或更新程序沿用原编号。
2. 在 `catalog.json` 的顶层 `papers` 增加记录，并在一个分支的 `papers` 列表插入编号。尚未合订时 `volume` 和 `pages` 均填 `null`。在该篇 `attachments` 中登记额外证书和输入文件，路径相对于论文目录。
3. 如需重排，在论文目录的副本中执行两次 `pdflatex -halt-on-error paper.tex`。这样可以保留原 PDF 与校验值。
4. 更新适用边界。补篇按轮次登记标题、摘要、标签、文件和复核入口。执行 `python3 papers.py --build` 会重新生成首页最新条目、补篇索引、`guide/` 和 [SHA256SUMS](SHA256SUMS)。提交前审查清单差异，再运行单篇复核、目录检查和单元测试。

</details>

## Reproduction

Choose a paper in the [index](guide/README.md). Replace 19 in `python3 papers.py 19 --json` or `python3 papers.py 19 --verify` to inspect its record or replay its checks. Use `python3 papers.py --check` for index and file integrity. Cite SimonkingCat, title, number, volume, publication date and the revision used.
