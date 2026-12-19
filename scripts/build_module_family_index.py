from pathlib import Path
import argparse
import sys
parser = argparse.ArgumentParser(description="从仓库根目录运行，按模块名前缀输出 Markdown 导航。")
parser.parse_args()
repo_root=Path.cwd()
kit_dir=repo_root/"lean"/"GoldbachCircleToolkit"
if not kit_dir.is_dir():
    print(f"错误：找不到源码目录 {kit_dir}。请从仓库根目录运行。",file=sys.stderr,)
    sys.exit(1)
prefixes=("Bessel","Cubic","DI","Montgomery","Zeta")
groups={}
for source_path in kit_dir.glob("*.lean"):
    if source_path.is_file():
        module_name=source_path.stem
        for prefix in prefixes:
            if module_name.startswith(prefix):
                groups.setdefault(prefix,[]).append((module_name,source_path))
for prefix in sorted(groups):
    print(f"## {prefix}") 
    sorted_items=sorted(groups[prefix],key=lambda item:item[0])
    for module_name,source_path in sorted_items:
        source_link=source_path.relative_to(repo_root).as_posix()
        print(f"- [`{module_name}`]({source_link})")  
    print()