"""Browse the collection, run a paper's checks and regenerate the reading guide."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def load():
    data = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    topics, papers = data["topics"], data["papers"]
    ids = [i for section in topics.values() for i in section["papers"]]
    if data["schema"] != 1 or sorted(ids) != sorted(papers):
        raise ValueError("Each paper must occur in exactly one primary topic")
    for key, topic in topics.items():
        if not re.fullmatch("[a-z-]+", key) or set(topic["related"]) - topics.keys():
            raise ValueError(key)
        for i in topic["papers"]:
            p = papers[i]
            if not i.isdecimal() or not re.fullmatch(i + "-[a-z0-9-]+", p["folder"]):
                raise ValueError(p["folder"])
            p["topic"] = key
            p["check"] = "verify.py" if i == "01" else "check.py"
    return topics, papers


def search(query):
    """Return records selected by topic, paper number or search string."""
    topics, papers = load()
    q = str(query).strip().casefold()
    if q.isdecimal():
        ids = [q.zfill(2)] if q.zfill(2) in papers else []
    elif q in topics:
        ids = topics[q]["papers"]
    else:
        ids = [n for n, p in papers.items()
               if q in " ".join([p["title"], p["english"], p["folder"], p["summary"]]).casefold()]
        if not ids:
            ids = [i for t in topics.values() if q in " ".join(t["tags"]).casefold()
                   for i in t["papers"]]
    return {n: papers[n] for n in ids}


def supplements(query=None):
    """Use explicit round keys for JSON. Ordinary paper queries retain their schema."""
    items = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))["supplements"]
    q = str(query or "").strip().casefold()
    keys = sorted(items, key=lambda k: int(k[1:]), reverse=True)
    if q == "latest":
        q = keys[0]
    if re.fullmatch("r[0-9]+", q):
        return {q: items[q]} if q in items else {}
    return {k: items[k] for k in keys if not q or q in items[k]["topics"]
            or (not q.isdecimal() and
                any(q in word.casefold() for word in [items[k]["label"], *items[k]["tags"]]))}


def verify(number):
    """Run one original checker from its own directory, preserving the published log."""
    n = str(number).zfill(2)
    p = load()[1][n]
    subprocess.run([sys.executable, "-B", p["check"]], cwd=ROOT / p["folder"], check=True)


def guides(topics, papers):
    tick = chr(96)
    home = ["# 按编号查论文", "", "[返回主线](../README.md) · [复核与计算](../MODELS.md) · [研究边界](../REVIEW.md)", "",
            "最新补篇　" + " · ".join(f"[{r['label']}](../{r['path']})" for r in supplements().values()), "",
            "编号固定。页码对应所在合订本。点击研究分支可查看相关论文、模型限制和待核问题。", "",
            "| 编号 | 研究稿 | 分支 | 册 / 页 |", "|---|---|---|---|"]
    for i, p in papers.items():
        f, t = p["folder"], p["topic"]
        pages = "{0} / {1}–{2}".format(p["volume"], *p["pages"]) if p["pages"] else "单篇"
        home.append(f"| {i} | [{p['title']}](../{f}/paper.pdf)<br>[{p['english']}](../{f}/README.md) | [{topics[t]['name']}]({t}.md) | {pages} |")
    yield "guide/README.md", "\n".join(home) + "\n"
    for key, t in topics.items():
        lines = [f"# {t['name']}", "", "[返回主线](../README.md) · [按编号查阅](README.md) · [复核说明](../USAGE.md)", "",
                 f"**{t['question']}** {t['reading']}", "", f"输入包括{t['inputs']}", "", f"结果包括{t['outputs']}", "",
                 "| 论文 | 结论与适用条件 | 复核 |", "|---|---|---|"]
        for i in t["papers"]:
            p = papers[i]
            f = "../" + p["folder"]
            lines.append(f"| [{i} · {p['title']}]({f}/paper.pdf) | {p['summary']} | "
                         f"[说明]({f}/README.md) · [源码]({f}/paper.tex) · [程序]({f}/{p['check']}) · [记录]({f}/verification.log) |")
        for r in supplements(key).values():
            lines.extend(["", f"[{r['label']}](../{r['path']}) · [复算记录](../{r['log']})"])
        if key in {"observe", "risk", "memory", "action"}:
            lines.extend(["", "[可直接运行的模型与示例](../MODELS.md)"])
        related = " · ".join(f"[{topics[k]['name']}]({k}.md)" for k in t["related"])
        lines.extend(["", "## 使用边界", "", t["limits"], "", "## 可以接着问", "", t["continuation"],
                      "", f"相关分支　{related}", "", f"导出本分支　{tick}python3 papers.py {key} --json{tick}"])
        yield f"guide/{key}.md", "\n".join(lines) + "\n"


def maintain(build=False):
    topics, papers = load()
    for rel, text in guides(topics, papers):
        path = ROOT / rel
        if build:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="\n")
        if path.read_text(encoding="utf-8") != text:
            raise ValueError("Stale guide " + rel)
    for n, p in papers.items():
        for name in ("paper.pdf", "paper.tex", "README.md", p["check"], "verification.log"):
            path = ROOT / p["folder"] / name
            if not path.is_file() or not path.stat().st_size:
                raise ValueError(str(path))
    manifest = ROOT / "SHA256SUMS"
    # Explicit inventory avoids including untracked files or PDF build products.
    names = {"Chaos-Papers-v{}.pdf".format(p["volume"]) for p in papers.values() if p["volume"]}
    names.update(rel for rel, _ in guides(topics, papers))
    names.update(("README.md", "USAGE.md", "REVIEW.md", "catalog.json", "models.py",
                  "papers.py", "MODELS.md", "test_models.py", "test_papers.py"))
    for p in papers.values():
        names.update(p["folder"] + "/" + x for x in p.get("attachments", ()))
        names.update(p["folder"] + "/" + x for x in
                     ("paper.pdf", "paper.tex", "README.md", p["check"], "verification.log"))
    for key, record in supplements().items():
        files = set(record["files"])
        expected = {record[k] for k in ("verify", "path", "log")} | set(record.get("related", []))
        if (not expected <= files or set(record["topics"]) - topics.keys()
                or any(not name.startswith("supplements/") for name in files)
                or names & files or len(files) != len(record["files"])):
            raise ValueError("Invalid supplement inventory " + key)
        names.update(files)
    for f in names:
        path = ROOT / f
        if not path.resolve().is_relative_to(ROOT) or path.is_symlink() or not path.is_file():
            raise ValueError(f)
    hashes = "".join(hashlib.sha256((ROOT / f).read_bytes()).hexdigest() + "  " + f + "\n"
                     for f in sorted(names))
    if build:
        manifest.write_text(hashes, encoding="utf-8", newline="\n")
    if manifest.read_text(encoding="utf-8") != hashes:
        raise ValueError("SHA256SUMS differs. Inspect changed files before rebuilding.")
    print(f"OK · {len(topics)} topics · {len(papers)} papers · {len(names)} files checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?", help="分支、论文编号、关键词或补篇 r81、r82、r83、r84、r85、r86、r87、r88、r89、r90、r91、r92、latest")
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--json", action="store_true", help="输出 JSON")
    actions.add_argument("--verify", action="store_true", help="按论文编号运行原复核脚本")
    actions.add_argument("--check", action="store_true", help="检查目录、附件和校验清单")
    actions.add_argument("--build", action="store_true", help="按 catalog.json 更新导读和校验清单")
    args = parser.parse_args()
    topics, papers = load()
    if args.verify:
        if not args.query or args.query.zfill(2) not in papers:
            parser.error("请指定一个论文编号，例如 19 --verify")
        verify(args.query)
    elif args.check or args.build:
        if args.query is not None:
            parser.error("目录检查或生成不接收检索词")
        maintain(args.build)
    elif args.query is None:
        if args.json:
            print(json.dumps(topics, ensure_ascii=False, indent=2))
        else:
            for key, t in topics.items():
                print(f"{key:9}  {t['question']}  {' '.join(t['papers'])}")
    else:
        explicit = re.fullmatch(r"latest|r[0-9]+", args.query.strip().casefold())
        recent = supplements(args.query) if explicit or not args.json else {}
        rows = {} if explicit else search(args.query)
        if not rows and not recent:
            parser.error("没有匹配项")
        if args.json:
            print(json.dumps(recent if explicit else rows, ensure_ascii=False, indent=2))
        else:
            for r in recent.values():
                print(r['label'], r['path'], *r.get('related', []), sep="\n")
                print(f"python3 -B {r['verify']}  ·  {r['log']}")
            for i, p in rows.items():
                print(f"{i}  {p['title']}  ·  {p['folder']}/paper.pdf\n    {p['summary']}")
                if len(rows) == 1:
                    print(p["english"], "·", " / ".join(p["requires"]) or "Python 标准库")
                    print(f"python3 papers.py {i} --verify")


if __name__ == "__main__":
    main()
