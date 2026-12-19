"""Print a Markdown source index for selected Tier 1 module families."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

DEFAULT_PREFIXES = ("Bessel", "Cubic", "DI", "Montgomery", "Zeta")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="从仓库根目录运行，按模块名前缀输出 Markdown 导航。"
    )
    parser.add_argument(
        "--prefix", action="append", metavar="NAME",
        help="可重复指定前缀，默认使用 " + ", ".join(DEFAULT_PREFIXES),
    )
    parser.add_argument(
        "--all", action="store_true", help="同时列出未匹配前缀的模块。",
    )
    args = parser.parse_args(argv)
    prefixes = args.prefix or DEFAULT_PREFIXES
    if any(not name.isascii() or not name.isidentifier() for name in prefixes):
        parser.error("前缀应为非空 ASCII 标识符")

    kit_dir = Path("lean") / "GoldbachCircleToolkit"
    if not kit_dir.is_dir():
        print(f"错误：找不到源码目录 {kit_dir}。请从仓库根目录运行。", file=sys.stderr)
        return 1

    # Assign each source to its longest matching prefix, independent of argument order.
    groups: dict[str, list[Path]] = {}
    for source in sorted(kit_dir.glob("*.lean")):
        if not source.is_file():
            continue
        match = max((p for p in prefixes if source.stem.startswith(p)), key=len, default=None)
        if match or args.all:
            groups.setdefault(match or "其他模块", []).append(source)

    for title, sources in sorted(groups.items()):
        print(f"## {title}")
        for source in sources:
            print(f"- [`{source.stem}`]({source.as_posix()})")
        print()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
