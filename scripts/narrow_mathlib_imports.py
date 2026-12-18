#!/usr/bin/env python3
"""Audit and narrow monolithic `import Mathlib` headers in Tier-1 Lean modules.

Over 70% of `lean/GoldbachCircleToolkit/*.lean` modules currently import the entire
`Mathlib` monolith (6-7 GB peak RAM and ~25-30s cold elaboration per file). This
stdlib-only CLI provides two deterministic workflows:

1. `audit`: Offline scan of Tier-1 modules reporting monolithic `import Mathlib`
   usage and ranking the easiest narrowing candidates (smallest LOC, zero/fewest
   local monolithic dependencies) for contributors and agents.
2. `narrow`: Uses an external Lean/Lake project (via `scripts/lean_project.py` and
   `--project <goldbach-proofs>/lean`) to probe `#min_imports` on a temporary copy
   of each target file, rewrites only the top `import` block in a temporary
   candidate, verifies the narrowed file compiles cleanly with Gate-5 flags
   (`-DautoImplicit=false -DrelaxedAutoImplicit=false -R <toolkit>/lean`), and
   only writes back when `--apply` is passed (optionally syncing the matching
   catalog entry in `docs/catalog.d/<Id>.json` or `docs/tool_catalog.json`).

Usage:
    python scripts/narrow_mathlib_imports.py audit [--root PATH] [--top N] [--json]
    python scripts/narrow_mathlib_imports.py narrow FILE [FILE ...] --project PATH [--build-dir DIR] [--apply] [--update-catalog]
"""
from __future__ import annotations

import argparse
import difflib
import io
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import lean_project as LP  # noqa: E402
from check_tool_catalog import parse_lean_imports, strip_lean_comments_and_strings  # noqa: E402

TIER1_REL = Path("lean") / "GoldbachCircleToolkit"
_IMPORT_LINE_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_'.]+)\s*$")
_SKIP_MIN_IMPORT_PREFIXES = ("Init", "Std", "Lean", "ImportGraph", "Batteries")
GATE5_LEAN_FLAGS = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false")


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def audit_tier1_imports(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Scan `lean/GoldbachCircleToolkit/*.lean` and rank monolithic `import Mathlib` modules."""
    root = Path(root).resolve()
    kit_dir = root / TIER1_REL
    if not kit_dir.is_dir():
        raise FileNotFoundError(f"{TIER1_REL.as_posix()} not found under {root}")

    modules: list[dict[str, Any]] = []
    monolithic_names: set[str] = set()
    for path in sorted(kit_dir.glob("*.lean")):
        if not path.is_file() or path.name == "Examples.lean":
            continue
        source = path.read_text(encoding="utf-8")
        imports = parse_lean_imports(source)
        mod_name = f"GoldbachCircleToolkit.{path.stem}"
        has_full = "Mathlib" in imports
        if has_full:
            monolithic_names.add(mod_name)
        line_count = source.count("\n") + int(bool(source and not source.endswith("\n")))
        local_deps = [imp for imp in imports if imp.startswith("GoldbachCircleToolkit.")]
        modules.append(
            {
                "id": path.stem,
                "module": mod_name,
                "path": path.relative_to(root).as_posix(),
                "lines": line_count,
                "imports": imports,
                "local_deps": local_deps,
                "has_full_mathlib": has_full,
            }
        )

    candidates: list[dict[str, Any]] = []
    for row in modules:
        if not row["has_full_mathlib"]:
            continue
        mono_deps = [dep for dep in row["local_deps"] if dep in monolithic_names]
        candidates.append(
            {
                "id": row["id"],
                "path": row["path"],
                "lines": row["lines"],
                "local_dep_count": len(row["local_deps"]),
                "monolithic_local_deps": mono_deps,
            }
        )

    # Easiest to narrow first: no monolithic local deps, fewest local deps, smallest LOC.
    candidates.sort(key=lambda c: (len(c["monolithic_local_deps"]), c["local_dep_count"], c["lines"], c["id"]))
    total = len(modules)
    mono_count = len(candidates)
    return {
        "total_modules": total,
        "monolithic_mathlib_count": mono_count,
        "targeted_count": total - mono_count,
        "monolithic_ratio": round(mono_count / total, 4) if total else 0.0,
        "candidates": candidates,
    }


def parse_min_imports_output(output: str) -> list[str]:
    """Extract sorted, deduplicated non-core imports from Lean `#min_imports` output."""
    found: list[str] = []
    seen: set[str] = set()
    for line in output.splitlines():
        m = _IMPORT_LINE_RE.match(line)
        if not m:
            continue
        mod = m.group(1)
        if any(mod == p or mod.startswith(p + ".") for p in _SKIP_MIN_IMPORT_PREFIXES):
            continue
        if mod not in seen:
            seen.add(mod)
            found.append(mod)
    return sorted(found)


def replace_import_header(source: str, new_imports: list[str]) -> str:
    """Replace the top-level `import` block in `source`, preserving header comments and body."""
    if not new_imports:
        raise ValueError("new_imports must be non-empty")
    stripped_lines = strip_lean_comments_and_strings(source).splitlines()
    raw_lines = source.splitlines(keepends=True)

    first_import: int | None = None
    last_import: int | None = None
    for idx, stripped in enumerate(stripped_lines):
        tokens = stripped.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] == "import":
            if first_import is None:
                first_import = idx
            last_import = idx
        else:
            break

    if first_import is None or last_import is None:
        raise ValueError("source does not contain a top-level import block")

    new_block = [f"import {mod}\n" for mod in new_imports]
    return "".join(raw_lines[:first_import] + new_block + raw_lines[last_import + 1 :])


def detect_project_dir(root: Path, project: Path | None) -> Path | None:
    """Resolve an external Lake/Lean project directory (with `lean-toolchain`)."""
    candidates: list[Path] = []
    if project is not None:
        p = project.resolve()
        candidates.extend([p, p / "lean"])
    else:
        # Auto-detect when mounted under `<goldbach-proofs>/research/grh-circle-toolkit/`.
        if root.parent.name == "research":
            candidates.append(root.parent.parent / "lean")
    for cand in candidates:
        if (cand / "lean-toolchain").is_file():
            return cand
    return None


def build_lean_invocation(
    *,
    root: Path,
    project: Path | None = None,
    elan_home: Path | None = None,
    build_dirs: list[Path] | None = None,
    lean_cmd: list[str] | None = None,
) -> tuple[list[str], dict[str, str], Path]:
    """Build `(cmd, env, cwd)` for invoking Lean using `lean_project.py` or a custom `--lean-cmd`."""
    toolkit_lean = root / "lean"
    extra_paths = [str(d.resolve()) for d in (build_dirs or [])]
    if toolkit_lean.is_dir():
        extra_paths.append(str(toolkit_lean.resolve()))

    if lean_cmd is not None:
        env = os.environ.copy()
        if extra_paths:
            existing = env.get("LEAN_PATH", "")
            parts = [*extra_paths, *([existing] if existing else [])]
            env["LEAN_PATH"] = os.pathsep.join(parts)
        cwd = toolkit_lean if toolkit_lean.is_dir() else root
        return list(lean_cmd), env, cwd

    proj_dir = detect_project_dir(root, project)
    if proj_dir is None:
        raise ValueError(
            "no Lake project with lean-toolchain found; pass --project <goldbach-proofs>/lean "
            "(goldbach-grh-circle-toolkit/lean intentionally has no lakefile per CONTRIBUTING.md §2.2) "
            "or pass --lean-cmd"
        )
    env = LP.project_env(proj_dir, elan_home)
    lake_exe = LP.find_exe("lake", elan_home)
    lean_exe = LP.find_exe("lean", elan_home)
    base_lean_path = LP.lake_lean_path(proj_dir, env, lake_exe, cache=None)
    parts = [*extra_paths, *([base_lean_path] if base_lean_path else [])]
    env["LEAN_PATH"] = os.pathsep.join(parts)
    return [lean_exe], env, proj_dir


def _run_lean(
    lean_cmd: list[str],
    extra_args: list[str],
    lean_file: Path,
    cwd: Path,
    env: dict[str, str],
    timeout: int,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [*lean_cmd, *extra_args, str(lean_file)],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def _sync_catalog_entry(root: Path, target: Path, new_imports: list[str]) -> tuple[str | None, str | None]:
    """Update matching `docs/catalog.d/<Stem>.json` shard or legacy `docs/tool_catalog.json` entry.

    Returns `(updated_relpath, warning_message)`.
    """
    shard = root / "docs" / "catalog.d" / f"{target.stem}.json"
    if shard.is_file():
        obj = json.loads(shard.read_text(encoding="utf-8"))
        if isinstance(obj, dict) and obj.get("kind") == "lean":
            obj["imports"] = new_imports
            shard.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
            return shard.relative_to(root).as_posix(), None

    monolith = root / "docs" / "tool_catalog.json"
    if monolith.is_file():
        data = json.loads(monolith.read_text(encoding="utf-8"))
        entries = data.get("entries") if isinstance(data, dict) else None
        if isinstance(entries, list):
            try:
                rel_posix = target.resolve().relative_to(root.resolve()).as_posix()
            except ValueError:
                rel_posix = ""
            for entry in entries:
                if (
                    isinstance(entry, dict)
                    and entry.get("kind") == "lean"
                    and (entry.get("id") == target.stem or entry.get("path") == rel_posix)
                ):
                    entry["imports"] = new_imports
                    monolith.write_text(
                        json.dumps(data, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8",
                        newline="\n",
                    )
                    return "docs/tool_catalog.json", None

    return None, (
        f"no catalog entry found for {target.stem!r} in docs/catalog.d/ or docs/tool_catalog.json; "
        "update catalog imports manually so scripts/check_tool_catalog.py passes"
    )


def narrow_file(
    target: Path,
    *,
    root: Path = REPO_ROOT,
    project: Path | None = None,
    elan_home: Path | None = None,
    build_dirs: list[Path] | None = None,
    lean_cmd: list[str] | None = None,
    apply: bool = False,
    update_catalog: bool = False,
    timeout: int = 180,
) -> dict[str, Any]:
    """Probe `#min_imports` on `target`, verify the narrowed copy with Gate-5 flags, and optionally apply."""
    target = target.resolve()
    root = root.resolve()

    original = target.read_text(encoding="utf-8")
    old_imports = parse_lean_imports(original)
    if "Mathlib" not in old_imports:
        return {"path": str(target), "status": "SKIP_ALREADY_TARGETED", "old_imports": old_imports}

    try:
        cmd, env, cwd = build_lean_invocation(
            root=root,
            project=project,
            elan_home=elan_home,
            build_dirs=build_dirs,
            lean_cmd=lean_cmd,
        )
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return {"path": str(target), "status": "PROBE_FAILED", "stderr_tail": [str(exc)]}

    toolkit_lean = root / "lean"
    root_flag = ["-R", str(toolkit_lean)] if toolkit_lean.is_dir() else []
    verify_flags = [*GATE5_LEAN_FLAGS, *root_flag]

    with tempfile.TemporaryDirectory(prefix="flk_narrow_") as td:
        tmp_dir = Path(td)
        probe_path = tmp_dir / target.name
        probe_src = original.rstrip("\n") + "\n\n#min_imports\n"
        probe_path.write_text(probe_src, encoding="utf-8", newline="\n")
        probe = _run_lean(cmd, root_flag, probe_path, cwd=cwd, env=env, timeout=timeout)
        combined = (probe.stdout or "") + "\n" + (probe.stderr or "")
        new_imports = parse_min_imports_output(combined)
        if probe.returncode != 0 or not new_imports or "Mathlib" in new_imports:
            return {
                "path": str(target),
                "status": "PROBE_FAILED",
                "returncode": probe.returncode,
                "parsed_imports": new_imports,
                "stderr_tail": combined.strip().splitlines()[-8:],
            }

        # Preserve any local GoldbachCircleToolkit imports that were already present
        # plus the minimal Mathlib.* imports discovered by `#min_imports`.
        local_kept = [imp for imp in old_imports if imp.startswith("GoldbachCircleToolkit.") and imp not in new_imports]
        final_imports = sorted(set(new_imports) | set(local_kept))
        candidate_src = replace_import_header(original, final_imports)

        verify_path = tmp_dir / f"Verify_{target.name}"
        verify_path.write_text(candidate_src, encoding="utf-8", newline="\n")
        verify = _run_lean(cmd, verify_flags, verify_path, cwd=cwd, env=env, timeout=timeout)
        if verify.returncode != 0:
            v_err = ((verify.stdout or "") + "\n" + (verify.stderr or "")).strip().splitlines()[-8:]
            return {
                "path": str(target),
                "status": "VERIFY_FAILED",
                "returncode": verify.returncode,
                "candidate_imports": final_imports,
                "stderr_tail": v_err,
            }

    diff_text = "".join(
        difflib.unified_diff(
            original.splitlines(keepends=True),
            candidate_src.splitlines(keepends=True),
            fromfile=f"a/{target.name}",
            tofile=f"b/{target.name}",
            n=1,
        )
    )
    updated_catalog: str | None = None
    catalog_warning: str | None = None
    if apply:
        target.write_text(candidate_src, encoding="utf-8", newline="\n")
        if update_catalog:
            updated_catalog, catalog_warning = _sync_catalog_entry(root, target, final_imports)

    result: dict[str, Any] = {
        "path": str(target),
        "status": "APPLIED" if apply else "VERIFIED_DRY_RUN",
        "old_imports": old_imports,
        "new_imports": final_imports,
        "updated_catalog_shard": updated_catalog,
        "diff": diff_text,
    }
    if catalog_warning is not None:
        result["catalog_warning"] = catalog_warning
    return result


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(description="Audit and narrow monolithic `import Mathlib` headers.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_audit = sub.add_parser("audit", help="Offline audit of monolithic `import Mathlib` usage in Tier 1")
    p_audit.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root (default: this repo)")
    p_audit.add_argument("--top", type=int, default=20, help="Number of top candidates to display (default: 20)")
    p_audit.add_argument("--json", action="store_true", help="Emit machine-readable JSON")

    p_narrow = sub.add_parser("narrow", help="Probe `#min_imports` and verify narrowed imports for file(s)")
    p_narrow.add_argument("files", nargs="+", type=Path, help="Target .lean file(s) to narrow")
    p_narrow.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root (default: this repo)")
    p_narrow.add_argument(
        "--project",
        type=Path,
        default=None,
        help="Path to external Lake project (<goldbach-proofs> or <goldbach-proofs>/lean)",
    )
    p_narrow.add_argument("--elan-home", type=Path, default=None, help="Optional ELAN_HOME directory")
    p_narrow.add_argument(
        "--build-dir",
        "-L",
        action="append",
        type=Path,
        default=[],
        help="Extra .olean directory to prepend to LEAN_PATH (repeatable)",
    )
    p_narrow.add_argument(
        "--lean-cmd",
        default=None,
        help="Optional explicit Lean command (shell-split), bypassing --project / lean_project.py",
    )
    p_narrow.add_argument("--apply", action="store_true", help="Write verified narrowed imports back to disk")
    p_narrow.add_argument(
        "--update-catalog",
        action="store_true",
        help="With --apply, also sync matching docs/catalog.d/<Id>.json or docs/tool_catalog.json imports",
    )
    p_narrow.add_argument("--timeout", type=int, default=180, help="Per-invocation Lean timeout seconds (default: 180)")
    p_narrow.add_argument("--json", action="store_true", help="Emit machine-readable JSON")

    args = parser.parse_args(argv)
    if args.command == "audit":
        report = audit_tier1_imports(args.root)
        if args.json:
            print(json.dumps(report, indent=2, ensure_ascii=False))
            return 0
        pct = report["monolithic_ratio"] * 100.0
        print(
            f"Tier-1 Mathlib import audit: {report['monolithic_mathlib_count']}/{report['total_modules']} "
            f"({pct:.1f}%) use monolithic `import Mathlib` ({report['targeted_count']} targeted)."
        )
        top_n = max(0, args.top)
        if top_n and report["candidates"]:
            print(f"Top {min(top_n, len(report['candidates']))} easiest narrowing candidates:")
            for row in report["candidates"][:top_n]:
                print(
                    f"  {row['lines']:4d} lines | local_deps={row['local_dep_count']} "
                    f"(mono={len(row['monolithic_local_deps'])}) | {row['path']}"
                )
        return 0

    lean_cmd = shlex.split(args.lean_cmd) if args.lean_cmd else None
    results = [
        narrow_file(
            f,
            root=args.root,
            project=args.project,
            elan_home=args.elan_home,
            build_dirs=args.build_dir,
            lean_cmd=lean_cmd,
            apply=args.apply,
            update_catalog=args.update_catalog,
            timeout=args.timeout,
        )
        for f in args.files
    ]
    failed = any(r["status"] in ("PROBE_FAILED", "VERIFY_FAILED") for r in results)
    if args.json:
        print(json.dumps(results, indent=2, ensure_ascii=False))
    else:
        for r in results:
            print(f"[{r['status']}] {r['path']}")
            if r.get("diff"):
                print(r["diff"].rstrip())
            if r.get("catalog_warning"):
                print(f"  warning: {r['catalog_warning']}", file=sys.stderr)
            if r.get("stderr_tail"):
                for line in r["stderr_tail"]:
                    print(f"  | {line}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
