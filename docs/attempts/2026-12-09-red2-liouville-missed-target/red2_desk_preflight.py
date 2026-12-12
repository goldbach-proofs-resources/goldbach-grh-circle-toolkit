#!/usr/bin/env python3
"""Pre-flight checks for a Goldbach desk submission.

The desk CLI refuses a submission unless

  * the working tree is clean (no modified and no untracked file),
  * the branch adds exactly one Lean file relative to the reported baseline,
  * that file is the one the task asked for.

This script performs the same checks locally and explains what is missing, so a
submission is not wasted on a mechanical mistake.  It also reports the local Lean
toolchain version, whether the proof file still contains `sorry`, and the community
dependency closure of the proof file together with its status in the online verified
module index (https://www.goldbach.tech/verified-imports.json).  A module that is
present in the repository but absent from that index is accepted by the local
compiler and may still be rejected by the online verification, so the check is
reported separately from the mechanical ones.

Usage:
    python red2_desk_preflight.py --work <repo> --gap <gap.file> [--base <rev>]
                             [--module-limit 32] [--index-cache <file>]

Exit codes: 0 = ready to submit, 1 = not ready (reasons on stdout), 2 = usage error.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import urllib.request

INDEX_URL = "https://www.goldbach.tech/verified-imports.json"


def strip_comments(text: str) -> str:
    """Remove Lean line and block comments so that prose is not mistaken for tactics."""
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def run_git(work: pathlib.Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(work), *args],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).stdout


def imports_of(path: pathlib.Path) -> list[str]:
    out: list[str] = []
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return out
    for line in text.splitlines():
        m = re.match(r"\s*import\s+([A-Za-z0-9_.]+)", line)
        if m:
            out.append(m.group(1))
    return out


def locate_module(lean_root: pathlib.Path, module: str) -> pathlib.Path | None:
    direct = lean_root.joinpath(*module.split(".")).with_suffix(".lean")
    if direct.exists():
        return direct
    for base in lean_root.rglob(module.replace(".", os.sep) + ".lean"):
        return base
    return None


def dependency_closure(lean_root: pathlib.Path, proof: pathlib.Path) -> list[str]:
    """Community modules reachable from the proof file by imports."""
    seen: set[str] = set()
    stack = [m for m in imports_of(proof) if not m.startswith("Mathlib")]
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        path = locate_module(lean_root, module)
        if path is None:
            continue
        for dep in imports_of(path):
            if not dep.startswith("Mathlib") and dep not in seen:
                stack.append(dep)
    return sorted(seen)


def verified_index(cache: pathlib.Path) -> dict | None:
    """Fetch the online verified module index, falling back to a cached copy."""
    try:
        with urllib.request.urlopen(INDEX_URL, timeout=30) as response:
            data = json.loads(response.read().decode("utf-8"))
        try:
            cache.write_text(json.dumps(data), encoding="utf-8")
        except OSError:
            pass
        return data
    except Exception:
        if cache.exists():
            try:
                return json.loads(cache.read_text(encoding="utf-8"))
            except Exception:
                return None
        return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", required=True, help="clone root of the proof repository")
    ap.add_argument("--gap", required=True, help="task file, e.g. lean/Conjectures/Goldbach/Foo.lean")
    ap.add_argument("--base", default=None, help="baseline commit (default: merge base with origin/main)")
    ap.add_argument("--module-limit", type=int, default=32, help="limit on community modules incl. transitive deps")
    ap.add_argument("--index-cache", default="verified-imports.json", help="cache for the online index")
    args = ap.parse_args()

    work = pathlib.Path(args.work).resolve()
    problems: list[str] = []
    notes: list[str] = []

    if not (work / ".git").exists():
        print(f"not a git work tree: {work}")
        return 2

    branch = run_git(work, "rev-parse", "--abbrev-ref", "HEAD").strip()
    notes.append(f"branch: {branch}")

    base = args.base
    if base is None:
        try:
            base = run_git(work, "merge-base", "HEAD", "refs/remotes/origin/main").strip()
        except subprocess.CalledProcessError:
            base = "HEAD"
    notes.append(f"base: {base}")

    status = run_git(work, "status", "--porcelain", "--untracked-files=all").strip()
    if status:
        problems.append("working tree is not clean:")
        for line in status.splitlines()[:10]:
            problems.append(f"    {line}")

    diff = run_git(work, "diff", "--name-status", "-z", base, "HEAD", "--")
    fields = [f for f in diff.split("\0") if f]
    added = [f for i, f in enumerate(fields) if i % 2 == 1 and fields[i - 1].startswith("A")]
    other = [f for i, f in enumerate(fields) if i % 2 == 1 and not fields[i - 1].startswith("A")]
    if other:
        problems.append(f"branch changes files that are not additions: {other}")
    if len(added) != 1:
        problems.append(f"branch must add exactly one file, found {len(added)}: {added}")
    elif added[0].replace("\\", "/") != args.gap.replace("\\", "/"):
        problems.append(f"added file {added[0]!r} is not the task file {args.gap!r}")
    else:
        notes.append(f"single added file matches the task: {added[0]}")

    proof = work / args.gap
    if not proof.exists():
        problems.append(f"task file does not exist in the work tree: {args.gap}")
    else:
        text = proof.read_text(encoding="utf-8", errors="replace")
        code = strip_comments(text)
        if re.search(r"\bsorry\b", code):
            problems.append("proof file still mentions 'sorry'")
        if re.search(r"(?<![\w'])\badmit\b", code):
            problems.append("proof file still mentions 'admit'")
        notes.append(f"proof file: {proof.stat().st_size} bytes")

        lean_root = work / "lean"
        closure = dependency_closure(lean_root, proof)
        notes.append(f"community modules in the dependency closure: {len(closure)} (limit {args.module_limit})")
        if len(closure) > args.module_limit:
            problems.append(f"dependency closure exceeds the module limit: {len(closure)} > {args.module_limit}")
        index = verified_index(pathlib.Path(args.index_cache))
        if index is None:
            notes.append("verified module index: could not be fetched")
        else:
            missing = [m for m in closure if m not in index]
            notes.append(f"modules absent from the online verified index: {len(missing)}")
            for m in missing:
                problems.append(
                    f"module not in the online verified index: {m} "
                    "(it exists in the repository, but the online verification may not have it)")

    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake.exe")
    if pathlib.Path(lake).exists():
        try:
            ver = subprocess.run([lake, "--version"], capture_output=True, text=True, timeout=60).stdout.strip()
            notes.append(f"lake: {ver}")
        except Exception:
            notes.append("lake: version query failed")
    else:
        notes.append("lake: not found on PATH")

    print("== notes ==")
    for n in notes:
        print(f"  {n}")
    if problems:
        print("== not ready ==")
        for p in problems:
            print(f"  {p}")
        return 1
    print("== ready ==")
    return 0


if __name__ == "__main__":
    sys.exit(main())
