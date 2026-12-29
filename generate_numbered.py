"""Build the numbered reading guide without relocating any Lean modules."""
import argparse
import csv
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SUBJECT = "物理lean形式化建模"
WIDTH = 50


def read_csv(name):
    with (ROOT / name).open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream))


def pages():
    topics = {r["lean_path"]: r for r in read_csv("Topics/TOPICS.csv")}
    rows = read_csv("CATALOG.csv")
    rows = [r for r in rows if r["status"] == "main"]
    home = [f"# {SUBJECT} · 编号目录", "",
            f"共 {len(rows)} 项，每 {WIDTH} 项一组。进入编号可查看 Lean 源码与核验记录。",
            "勘误另列在完整清单中。", "",
            "[项目首页](../README.md) · [按主题浏览](../Topics/README.md) · [完整清单](../CATALOG.csv)", "",
            "| 编号范围 | 项数 | 首项 | 末项 |", "| --- | ---: | --- | --- |"]
    seen = set()
    for start in range(0, len(rows), WIDTH):
        group = rows[start:start + WIDTH]
        label = f"{start + 1}-{start + WIDTH}"
        home.append(f"| [{label}]({label}/) | {len(group)} | {group[0]['module']} | {group[-1]['module']} |")
        section = [f"# {SUBJECT} · {label}", "", "[全部编号](../) · [项目首页](../../README.md)", "",
                   "| 编号 | 模块 | 主题 |", "| ---: | --- | --- |"]
        for i, row in enumerate(group, start + 1):
            source = row["lean_file"]
            log = row["audit_log"]
            topic = topics[source]
            if (source in seen or not (ROOT / log).is_file() or
                    hashlib.sha256((ROOT / source).read_bytes()).hexdigest() != row["sha256"]):
                raise ValueError(source)
            seen.add(source)
            name = row["module"]
            field = topic["field_zh"]
            section.append(f"| [{i}]({i}/) | [{name}](../../{source}) | {field} |")
            yield f"{label}/{i}/README.md", "\n".join([
                f"# {SUBJECT} {i} · {name}", "", f"{field} / {topic['field_en']}", "",
                f"[打开 Lean 源码](../../../{source}) · [核验记录](../../../{log})", "",
                f"[返回 {label}](../) · [全部编号](../../)", ""])
        yield f"{label}/README.md", "\n".join(section) + "\n"
    home.extend(["", "更新目录时运行 `python3 generate_numbered.py`，用 `python3 generate_numbered.py --check` 检查。", ""])
    yield "README.md", "\n".join(home)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = ROOT / SUBJECT
    expected = {root / path: text.encode("utf-8") for path, text in pages()}
    for path, data in expected.items():
        if args.check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"Missing or stale: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    extra = set(root.rglob("README.md")) - set(expected)
    if extra:
        raise SystemExit(f"Check unexpected pages: {extra}")
    print(f"{len(expected)} numbered guide pages")


if __name__ == "__main__":
    main()
