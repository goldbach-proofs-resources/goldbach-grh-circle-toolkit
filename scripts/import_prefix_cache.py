"""Compile an ordered batch of trusted Lean 4.36.0 legacy source modules."""

from __future__ import annotations

import argparse
import os
from pathlib import Path, PureWindowsPath
import re
import shutil
import subprocess
import sys
import tempfile


DRIVER = Path(__file__).resolve().with_name("lean") / "ImportPrefixCache.lean"
COMPILER_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def module_path(name: str) -> Path:
    parts = name.split(".")
    if not all(
        part.replace("'", "_").isidentifier() and not PureWindowsPath(part).is_reserved()
        for part in parts
    ):
        raise ValueError(f"invalid portable module name: {name}")
    return Path(*parts).with_suffix(".lean")


def build(source_root: Path, output: Path, modules: list[str], lean: str) -> int:
    if not source_root.is_dir():
        raise ValueError(f"missing source directory: {source_root}")
    if output.exists() or output.is_symlink():
        raise ValueError(f"output path already exists: {output}")
    paths = [module_path(name) for name in modules]
    if len(set(paths)) != len(paths):
        raise ValueError("duplicate module in batch")
    for path in paths:
        if not (source_root / path).is_file():
            raise ValueError(f"missing source: {path}")

    executable = shutil.which(lean)
    if executable is None:
        raise ValueError(f"Lean executable not found: {lean}")
    executable = str(Path(executable).absolute())
    version = subprocess.run(
        [executable, "--version"], cwd=source_root, capture_output=True, text=True, check=True
    ).stdout
    if not re.search(r"\bversion 4\.36\.0,", version) or COMPILER_COMMIT not in version:
        raise ValueError(f"requires the Lean 4.36.0 release compiler, found {version.strip()}")

    output.parent.mkdir(parents=True, exist_ok=True)
    external = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix=".lean-prefix-cache-", dir=output.parent) as temp:
        artifacts = Path(temp) / "artifacts"
        artifacts.mkdir()
        for path in paths:
            if len(path.parts) > 1:
                (artifacts / path.parts[0]).mkdir(exist_ok=True)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(artifacts), *external])}
        result = subprocess.run(
            [executable, "-j1", "--run", str(DRIVER), str(artifacts), *modules],
            cwd=source_root, env=env,
        )
        if result.returncode:
            return result.returncode
        artifacts.rename(output)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True, help="directory containing module source paths")
    parser.add_argument("--out", type=Path, required=True, help="new output directory for the complete batch")
    parser.add_argument("--lean", default="lean", help="pinned Lean executable (default: lean on PATH)")
    parser.add_argument("modules", nargs="+", help="dotted module names, dependencies first")
    args = parser.parse_args(argv)
    try:
        return build(args.source_root.resolve(), args.out.absolute(), args.modules, args.lean)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
