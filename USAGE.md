# 找到论文、运行复核、复用结果

[研究主线](README.md) · [论文编号](guide/README.md) · [计算接口](MODELS.md) · [限制与勘误](REVIEW.md)

## 只读一条线

在仓库根目录运行。建议使用 Python 3.12，检索和三个计算接口只依赖标准库。所有路径相对于仓库根目录。

```sh
python3 papers.py
python3 papers.py observe
python3 papers.py 三体
python3 papers.py 19 --json
python3 papers.py action --json
```

不带参数时列出七条分支。编号对应唯一论文。分支名返回该分支的推荐阅读顺序。其他关键词先查中英文题名、文件夹名和中文概述。没有直接命中时再按分支标签查找。

可直接读取 [catalog.json](catalog.json)。版本 1 的 `topics` 给出输入、输出、边界、可继续追问的问题和关联分支，`papers` 按固定编号记录题名、目录、册与页码、复核依赖。分支下的 `papers` 决定归属和阅读顺序。命令和函数会给每条记录加上分支名与复核脚本名。

```python
from papers import search
from models import aligned_exit

paper = search("17")["17"]
print(paper["folder"], paper["check"], paper["topic"])
print(aligned_exit(6)["min_error"])  # 1/16
```

模型接口只接受论文已覆盖的参数。第 15 篇用于共同加权输入，第 16 篇的异质网络需要另外的状态与观测规则，不能把两者的费用互换。

## 独立复核

```sh
python3 papers.py --check
python3 -B -m unittest -v test_papers test_models
python3 papers.py 19 --verify
```

`--check` 比对索引、自动生成的导读、必要附件及文件散列。运行某篇的原程序用 `编号 --verify`。程序切换到该篇目录，复核结束后保留已发布的 verification.log。使用未启用优化的 Python，确保断言生效。第 35 篇的两项枚举并行运行，日志中的进度行顺序可能变化，核对时看每行的计数和最终结论。检查失败时命令返回非零状态。

| 编号 | 除 Python 3.12 外的复核环境 |
|---|---|
| 01 | SymPy 1.14.0、Lean 4.33.1。可用环境变量 LEAN 指定编译器路径 |
| 20、21、23 | SymPy 1.14.0 |
| 34 | NumPy 2.3.5 |
| 35 | 可按 c++ 调用的 GNU 兼容 C++17 编译器，完整重放可能需要几分钟 |
| 其他 | Python 标准库 |

如需重排正文，在相应论文目录执行两次 `pdflatex -halt-on-error paper.tex`。在副本中编译可保持已发布的 PDF 和校验值不变。

## 以后加入一篇

1. 保留已有编号和地址。新建独立目录，放入英文正文 paper.pdf、paper.tex、双语说明 README.md、复核脚本 check.py 及原样输出 verification.log。
2. 在 catalog.json 的 papers 增加一条记录，在一个分支的 papers 列表插入该编号。未合订时 volume 和 pages 均填 null。其他分支可在导读中引用该编号。
3. 如果有额外证书或输入文件，在该条记录的 attachments 数组中登记相对于该篇目录的文件名。运行 `python3 papers.py --build` 更新导读与校验值。该命令会按当前文件重算散列，提交前须核对变更范围，尤其是既有论文。
4. 运行该编号的复核、目录检查与单元测试。更新首页统计和相应的适用边界。仅改程序或勘误时沿用原编号。

## Reproduction

Run `python3 papers.py 19 --json` to find a manuscript, or replace 19 with another paper number. Run `python3 papers.py 19 --verify` to execute its original checks. A clean `--check` confirms index consistency and file integrity. See each paper for the scope of its mathematical arguments. Cite SimonkingCat, manuscript title, number, volume, 1 January 2027 and the version used.
