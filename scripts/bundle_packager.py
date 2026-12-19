#!/usr/bin/env python3
"""Offline pre-submission validator and DAG wave analyzer for `#8181` proof folders.

Validates multi-file `prove` folder submissions against the exact structural,
import-closure, and hygiene rules enforced by `goldbach-proofs#8181`
(`prepare_proof.py`, `receive-webhook.py`, `.github/scripts/outside-guard.mjs`)
and `goldbach-web#26` (`tools/cli/lean_guard.py`):

  * Layout (`bundle_path_valid`):
      - Entry file must be `lean/Conjectures/<C>/<L>.lean` where `<C>` and `<L>`
        match `[A-Z][A-Za-z0-9]*`;
      - Every helper file must live under the entry's same-name directory
        `lean/Conjectures/<C>/<L>/<Sub>/.../<Helper>.lean` with every segment
        matching `[A-Z][A-Za-z0-9]*`;
      - No extra files outside `entry` and `entry[:-5] + "/"`.
  * Caps:
      - `2 <= file_count <= 64` for `v=2` folder submissions (`1` file is valid
        for `v=1` single-file `goldbach submit`, or rejected when
        `--require-folder` is set);
      - `1 <= file_bytes <= 2 MiB` (`2,097,152` B) for every `.lean` file;
      - `total_bytes <= 8 MiB` (`8,388,608` B) across the submission.
  * Text & Filesystem Safety:
      - Strict UTF-8, strict LF (`\\n`) line endings, zero control bytes,
        zero invisible / Trojan bidirectional Unicode, zero symlinks
        (`followlinks=False`), zero `..` escapes, and zero case-insensitive
        path collisions.
  * Plain Import Header, Soundness, & Closure:
      - Plain top-of-file `import <Module>` header (one module per line) and
        zero occurrences of the word `import` after the import header (matching
        `outside-guard.mjs`);
      - Entry file declares at least one `theorem`;
      - Zero `sorry`, `admit`, `axiom`, `native_decide`, or kernel/meta escapes;
      - Acyclic intra-bundle `import` DAG, every helper module transitively
        reachable from the entry module, zero missing intra-namespace helpers,
        and `<= 32` external `Conjectures.*` community dependencies
        (`MAX_OUTSIDE = 32`, computed transitively when `--checkout` provides
        the base repository tree).

Note on packing & submission:
  This script intentionally does NOT write custom manifests or `.tar.gz`
  archives. Packing into a `GBDL\\x02` frame and registering a `v=2` upload
  ticket are handled directly by the official `goldbach-web` CLI
  (`goldbach submit`, `Goldbach-Proofs/goldbach-web#26`).

Pure Python 3.10+ standard library only. Independently authored (Apache-2.0).
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any

MAX_BUNDLE_FILES = 64
MAX_FILE_BYTES = 2 * 1024 * 1024    # 2 MiB per .lean file
MAX_BUNDLE_BYTES = 8 * 1024 * 1024  # 8 MiB total across folder submission
MAX_COMMUNITY_DEPS = 32

SKIP_WALK_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules"}

# Exact upstream `goldbach-proofs#8181` path and module patterns:
ENTRY_PATH_RE = re.compile(r"^lean/Conjectures/[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*\.lean$")
BUNDLE_PATH_RE = re.compile(
    r"^lean/Conjectures/[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*(?:/[A-Z][A-Za-z0-9]*)*\.lean$"
)
COMMUNITY_MODULE_RE = re.compile(r"^Conjectures(?:\.[A-Z][A-Za-z0-9]*){2,}$")
PLAIN_IMPORT_LINE_RE = re.compile(r"^import ([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)[ \t]*$")
WORD_IMPORT_RE = re.compile(r"(?:^|[^A-Za-z0-9_])import(?:[^A-Za-z0-9_]|$)")
ENTRY_THEOREM_LINE_RE = re.compile(
    r"^[ \t]*(?:@\[(?:local[ \t]+)?simp\][ \t]+)?(?:(?:private|protected)[ \t]+)?theorem[ \t]+([A-Za-z][A-Za-z0-9_.]*)"
)

BASE_PROJECT_ROOT_RE = re.compile(
    r"^(?:(?:ResearchSupport)(?:\.[A-Za-z][A-Za-z0-9_]*)*|(?:Lib|New)(?:\.[A-Za-z][A-Za-z0-9_]*)+|Main|Statements)$"
)

TOOLCHAIN_IMPORT_ROOTS = {
    "Mathlib",
    "Init",
    "Std",
    "Batteries",
    "Aesop",
}

FORBIDDEN_BUNDLE_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|opaque|partial|unsafe|native_decide|bv_decide|sorryAx"
    r"|ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler"
    r"|implemented_by|extern|run_cmd|run_tac|run_elab|run_meta|by_elab"
    r"|builtin_initialize|initialize|elab|macro|syntax|simproc)\b"
    r"|#[a-z_][a-z_]{2,}\b"
    r"|\b(?:Lean|System|IO|Elab|Meta|Lake)\b"
)

ALLOWED_LIMIT_SET_OPTION_RE = re.compile(
    r"\bset_option[ \t]+(?:maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats)"
    r"[ \t]+[0-9]+[ \t]+in(?![A-Za-z0-9_])"
)

CONTROL_CHAR_RE = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")
TROJAN_UNICODE_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\u2060\u2066-\u2069\ufeff]")
WINDOWS_DRIVE_RE = re.compile(r"^[A-Za-z]:")


def _load_stripper():
    precheck_path = (
        Path(__file__).resolve().parents[1]
        / "skills"
        / "lean-ci-memory-precommit"
        / "scripts"
        / "precheck.py"
    )
    spec = importlib.util.spec_from_file_location("_lean_ci_precheck", precheck_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load comment stripper from {precheck_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.strip_lean_comments_and_strings


strip_lean_comments_and_strings = _load_stripper()


@dataclass(frozen=True)
class BundleFileRecord:
    """Validated metadata and parsed imports for one `.lean` file in a `#8181` bundle."""

    rel_path: str
    module: str
    sha256: str
    size_bytes: int
    lines: int
    work_lines: int
    header_imports: list[str]
    intra_imports: list[str]
    external_toolchain_imports: list[str]
    external_base_imports: list[str]
    external_community_imports: list[str]


def _safe_print(text: str, *, stream: Any = None) -> None:
    out = sys.stdout if stream is None else stream
    enc = getattr(out, "encoding", None) or "utf-8"
    safe = text.encode(enc, errors="replace").decode(enc, errors="replace")
    print(safe, file=out)


def module_of_bundle_path(rel_path: str) -> str:
    """Convert `lean/Conjectures/<C>/<L>[/...].lean` to `Conjectures.<C>.<L>[...]`."""
    return rel_path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def bundle_path_valid(path: str, entry: str) -> bool:
    """Exact mirror of `prepare_proof.py::bundle_path_valid` in `goldbach-proofs#8181`."""
    return bool(
        isinstance(path, str)
        and BUNDLE_PATH_RE.fullmatch(path)
        and (path == entry or path.startswith(entry[:-5] + "/"))
    )


def canonical_manifest_bytes(files: list[dict[str, Any]]) -> bytes:
    """Exact mirror of `prepare_proof.py::canonical_manifest` in `goldbach-proofs#8181`."""
    slim = [
        {"bytes": item["bytes"], "path": item["path"], "sha256": item["sha256"]}
        for item in sorted(files, key=lambda x: x["path"])
    ]
    return json.dumps(slim, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _is_toolchain_import(mod: str) -> bool:
    root = mod.split(".", 1)[0]
    return root in TOOLCHAIN_IMPORT_ROOTS


def _is_grh_base_import(mod: str) -> bool:
    return (
        mod in ("Main", "Statements")
        or mod.startswith("New.")
        or mod == "ResearchSupport.GRH"
        or mod.startswith("ResearchSupport.GRHSource.")
    )


def _find_case_collisions(rel_paths: list[str]) -> list[tuple[str, str]]:
    seen: dict[str, tuple[str, bool, str]] = {}
    collisions: set[tuple[str, str]] = set()
    for raw in sorted(set(rel_paths)):
        rel = raw.replace("\\", "/").strip("/")
        if not rel:
            continue
        parts = rel.split("/")
        for depth in range(1, len(parts) + 1):
            prefix = "/".join(parts[:depth])
            is_dir = depth < len(parts)
            key = prefix.casefold()
            prev = seen.get(key)
            if prev is None:
                seen[key] = (prefix, is_dir, rel)
            else:
                prev_prefix, prev_is_dir, prev_rel = prev
                if prev_prefix != prefix or prev_is_dir != is_dir:
                    pair = (prev_rel, rel) if prev_rel <= rel else (rel, prev_rel)
                    if pair[0] != pair[1]:
                        collisions.add(pair)
    return sorted(collisions)


def _normalize_entry_arg(raw_entry: str, problems: list[str]) -> str | None:
    cleaned = raw_entry.strip()
    if not cleaned:
        problems.append("[INVALID_ENTRY_PATH] --entry must be a non-empty path or module name")
        return None
    posix_raw = cleaned.replace("\\", "/")
    if posix_raw.startswith("/") or WINDOWS_DRIVE_RE.match(cleaned):
        problems.append(f"[ENTRY_PATH_ESCAPE] --entry {raw_entry!r} must be repo-relative")
        return None
    rel_norm = PurePosixPath(posix_raw)
    if ".." in rel_norm.parts:
        problems.append(f"[ENTRY_PATH_ESCAPE] --entry {raw_entry!r} must not contain '..' traversal")
        return None

    norm_str = rel_norm.as_posix()
    # Allow passing module name `Conjectures.<C>.<L>` or `Conjectures/<C>/<L>.lean`
    if not norm_str.endswith(".lean") and "/" not in norm_str and norm_str.startswith("Conjectures."):
        norm_str = "lean/" + norm_str.replace(".", "/") + ".lean"
    elif norm_str.startswith("Conjectures/") and norm_str.endswith(".lean"):
        norm_str = "lean/" + norm_str

    if not ENTRY_PATH_RE.fullmatch(norm_str):
        problems.append(
            f"[INVALID_ENTRY_PATH] entry {raw_entry!r} (normalized: {norm_str!r}) must match "
            "`lean/Conjectures/<C>/<L>.lean` with PascalCase alphanumeric segments `[A-Z][A-Za-z0-9]*`"
        )
        return None
    return norm_str


def _scan_plain_imports(raw_text: str, clean_text: str) -> tuple[list[str], list[tuple[int, str]], int]:
    """Mirror `outside-guard.mjs::checkImports` plain top-of-file header rule + count work lines."""
    raw_lines = raw_text.split("\n")
    header_imports: list[str] = []
    seen_set: set[str] = set()
    post_header_import_lines: list[tuple[int, str]] = []

    i = 0
    n = len(raw_lines)
    while i < n:
        ln = raw_lines[i]
        if ln.strip() == "":
            i += 1
            continue
        m = PLAIN_IMPORT_LINE_RE.match(ln)
        if not m:
            break
        mod_name = m.group(1)
        if mod_name not in seen_set:
            seen_set.add(mod_name)
            header_imports.append(mod_name)
        i += 1

    while i < n:
        if WORD_IMPORT_RE.search(raw_lines[i]):
            post_header_import_lines.append((i + 1, raw_lines[i].strip()[:80]))
        i += 1

    work_lines = 0
    in_clean_header = True
    for cln in clean_text.splitlines():
        toks = cln.split()
        if not toks:
            continue
        if in_clean_header and toks[0] == "import":
            continue
        in_clean_header = False
        work_lines += 1

    return header_imports, post_header_import_lines, work_lines


def _find_cycle_trace(nodes: list[str], deps_of: dict[str, list[str]]) -> list[str]:
    state: dict[str, int] = {n: 0 for n in nodes}
    stack: list[str] = []
    pos_in_stack: dict[str, int] = {}

    for start in sorted(nodes):
        if state[start] != 0:
            continue
        call_stack: list[tuple[str, int]] = [(start, 0)]
        state[start] = 1
        pos_in_stack[start] = len(stack)
        stack.append(start)

        while call_stack:
            u, idx = call_stack[-1]
            nbrs = deps_of.get(u, [])
            if idx < len(nbrs):
                call_stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                if state.get(v, 0) == 1:
                    return stack[pos_in_stack[v] :] + [v]
                if state.get(v, 0) == 0:
                    state[v] = 1
                    pos_in_stack[v] = len(stack)
                    stack.append(v)
                    call_stack.append((v, 0))
            else:
                call_stack.pop()
                state[u] = 2
                stack.pop()
                pos_in_stack.pop(u, None)
    return []


def _compute_waves_and_critical_path(
    modules: list[str],
    intra_deps: dict[str, list[str]],
) -> tuple[list[list[str]], list[str], list[str]]:
    in_deg: dict[str, int] = {m: len(intra_deps[m]) for m in modules}
    dependents: dict[str, list[str]] = {m: [] for m in modules}
    for m in modules:
        for dep in intra_deps[m]:
            if dep in dependents:
                dependents[dep].append(m)
    for m in dependents:
        dependents[m].sort()

    remaining: set[str] = set(modules)
    waves: list[list[str]] = []
    while remaining:
        ready = sorted(m for m in remaining if in_deg[m] == 0)
        if not ready:
            break
        waves.append(ready)
        for m in ready:
            remaining.remove(m)
            for child in dependents[m]:
                in_deg[child] -= 1

    if remaining:
        return waves, [], sorted(remaining)

    topo = [m for wave in waves for m in wave]
    if not topo:
        return waves, [], []

    best_len: dict[str, int] = {}
    best_prev: dict[str, str | None] = {}
    for m in topo:
        if not intra_deps[m]:
            best_len[m] = 1
            best_prev[m] = None
        else:
            best_dep = sorted(intra_deps[m], key=lambda d: (-best_len[d], d))[0]
            best_len[m] = best_len[best_dep] + 1
            best_prev[m] = best_dep

    end_mod = sorted(topo, key=lambda m: (-best_len[m], m))[0]
    chain: list[str] = []
    cur: str | None = end_mod
    while cur is not None:
        chain.append(cur)
        cur = best_prev[cur]
    chain.reverse()
    return waves, chain, []


def _compute_transitive_outside_closure(
    direct_outside: set[str],
    bundle_mod_set: set[str],
    repo_root: Path,
    problems: list[str],
) -> tuple[list[str], bool]:
    """Traverse `repo_root/lean/<Mod>.lean` when available (`--checkout`) to measure full outside closure."""
    lean_root = repo_root / "lean"
    if not lean_root.is_dir():
        return sorted(direct_outside), False

    visited: set[str] = set()
    active: set[str] = set()
    complete = True

    def _visit(mod: str, importer: str | None) -> None:
        nonlocal complete
        if mod in active:
            problems.append(f"[OUTSIDE_IMPORT_CYCLE] external community import cycle involving {mod!r}")
            return
        if mod in visited:
            return
        if mod in bundle_mod_set:
            problems.append(
                f"[OUTSIDE_IMPORTS_BUNDLE] external module {importer!r} imports bundle module {mod!r}"
            )
            return
        src_path = lean_root / Path(*mod.split(".")).with_suffix(".lean")
        if src_path.is_symlink():
            problems.append(f"[SYMLINK_FORBIDDEN] external dependency {mod!r} is a symlink")
            return
        if not src_path.is_file():
            complete = False
            visited.add(mod)
            return
        active.add(mod)
        visited.add(mod)
        try:
            text = src_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            complete = False
            active.remove(mod)
            return
        for raw_ln in text.splitlines():
            if not raw_ln.strip():
                continue
            m = PLAIN_IMPORT_LINE_RE.match(raw_ln)
            if not m:
                break
            dep = m.group(1)
            if dep == "Conjectures" or dep.startswith("Conjectures."):
                if not COMMUNITY_MODULE_RE.fullmatch(dep):
                    problems.append(
                        f"[INVALID_OUTSIDE_IMPORT] external module {mod!r} imports invalid module {dep!r}"
                    )
                else:
                    _visit(dep, mod)
        active.remove(mod)

    for root_mod in sorted(direct_outside):
        _visit(root_mod, None)
    return sorted(visited), complete


def validate_bundle(
    bundle_dir: Path,
    *,
    entry: str | None = None,
    checkout: bool = False,
    require_folder: bool = False,
) -> dict[str, Any]:
    """Validate `<BUNDLE_DIR>` against upstream `goldbach-proofs#8181` & `goldbach-web#26` rules."""
    problems: list[str] = []
    warnings: list[str] = []

    if not bundle_dir.exists():
        raise FileNotFoundError(f"bundle directory does not exist: {bundle_dir}")
    if bundle_dir.is_symlink():
        return {
            "valid": False,
            "problems": [f"[SYMLINK_FORBIDDEN] root {bundle_dir.name!r} must not be a symlink"],
            "warnings": [],
        }
    if not bundle_dir.is_dir():
        raise NotADirectoryError(f"bundle path is not a directory: {bundle_dir}")

    root_resolved = bundle_dir.resolve()
    normalized_entry: str | None = None
    if entry is not None:
        normalized_entry = _normalize_entry_arg(entry, problems)
    elif checkout:
        problems.append("[MISSING_ENTRY] --checkout mode requires explicit --entry lean/Conjectures/<C>/<L>.lean")

    lean_paths: list[tuple[str, Path]] = []
    all_rel_paths: list[str] = []

    if checkout:
        if normalized_entry is not None:
            # Verify no intermediate directory along `lean/Conjectures/<C>` is a symlink
            cur_chk = bundle_dir
            rel_parts = PurePosixPath(normalized_entry).parts
            parent_ok = True
            for part in rel_parts[:-1]:
                cur_chk = cur_chk / part
                if cur_chk.exists() and cur_chk.is_symlink():
                    problems.append(
                        f"[SYMLINK_FORBIDDEN] {cur_chk.relative_to(bundle_dir).as_posix()}: symlinked directory forbidden"
                    )
                    parent_ok = False
                    break

            entry_abs = bundle_dir / Path(normalized_entry)
            helper_dir = bundle_dir / Path(normalized_entry[:-5])

            if parent_ok:
                if not entry_abs.exists():
                    problems.append(f"[MISSING_ENTRY] entry file {normalized_entry!r} does not exist")
                elif entry_abs.is_symlink():
                    problems.append(f"[SYMLINK_FORBIDDEN] {normalized_entry}: symbolic links are forbidden")
                elif not entry_abs.is_file():
                    problems.append(f"[MISSING_ENTRY] {normalized_entry!r} is not a regular file")
                else:
                    all_rel_paths.append(normalized_entry)
                    lean_paths.append((normalized_entry, entry_abs))

                if helper_dir.exists():
                    if helper_dir.is_symlink():
                        problems.append(
                            f"[SYMLINK_FORBIDDEN] {normalized_entry[:-5]}: helper directory must not be a symlink"
                        )
                    elif helper_dir.is_dir():
                        for dirpath, dirnames, filenames in os.walk(helper_dir, followlinks=False):
                            keep_dirs: list[str] = []
                            for dname in sorted(dirnames):
                                if dname in SKIP_WALK_DIRS:
                                    continue
                                dpath = Path(dirpath) / dname
                                rel_d = dpath.relative_to(bundle_dir).as_posix()
                                if dpath.is_symlink():
                                    problems.append(
                                        f"[SYMLINK_FORBIDDEN] {rel_d}: symlinked directories are forbidden"
                                    )
                                    continue
                                try:
                                    dpath.resolve().relative_to(root_resolved)
                                except (OSError, ValueError):
                                    problems.append(f"[PATH_ESCAPE] {rel_d}: resolves outside root")
                                    continue
                                keep_dirs.append(dname)
                            dirnames[:] = keep_dirs

                            for fname in sorted(filenames):
                                fpath = Path(dirpath) / fname
                                rel_f = fpath.relative_to(bundle_dir).as_posix()
                                all_rel_paths.append(rel_f)
                                if fpath.is_symlink():
                                    problems.append(
                                        f"[SYMLINK_FORBIDDEN] {rel_f}: symbolic links are forbidden"
                                    )
                                    continue
                                try:
                                    fpath.resolve().relative_to(root_resolved)
                                except (OSError, ValueError):
                                    problems.append(f"[PATH_ESCAPE] {rel_f}: resolves outside root")
                                    continue
                                if not fname.endswith(".lean"):
                                    problems.append(
                                        f"[UNEXPECTED_FILE] {rel_f}: helper directory may contain only .lean files"
                                    )
                                    continue
                                lean_paths.append((rel_f, fpath))
    else:
        for dirpath, dirnames, filenames in os.walk(bundle_dir, followlinks=False):
            keep_dirs = []
            for dname in sorted(dirnames):
                if dname in SKIP_WALK_DIRS:
                    continue
                dpath = Path(dirpath) / dname
                rel_d = dpath.relative_to(bundle_dir).as_posix()
                if dpath.is_symlink():
                    problems.append(
                        f"[SYMLINK_FORBIDDEN] {rel_d}: symlinked directories are forbidden in bundles"
                    )
                    continue
                try:
                    dpath.resolve().relative_to(root_resolved)
                except (OSError, ValueError):
                    problems.append(f"[PATH_ESCAPE] {rel_d}: resolves outside bundle root")
                    continue
                keep_dirs.append(dname)
            dirnames[:] = keep_dirs

            for fname in sorted(filenames):
                fpath = Path(dirpath) / fname
                rel_f = fpath.relative_to(bundle_dir).as_posix()
                all_rel_paths.append(rel_f)
                if fpath.is_symlink():
                    problems.append(f"[SYMLINK_FORBIDDEN] {rel_f}: symbolic links are forbidden in bundles")
                    continue
                try:
                    fpath.resolve().relative_to(root_resolved)
                except (OSError, ValueError):
                    problems.append(f"[PATH_ESCAPE] {rel_f}: resolves outside bundle root")
                    continue
                if not fname.endswith(".lean"):
                    problems.append(
                        f"[UNEXPECTED_FILE] {rel_f}: #8181 folder submission may contain only .lean files"
                    )
                    continue
                lean_paths.append((rel_f, fpath))

    for first_c, second_c in _find_case_collisions(all_rel_paths):
        problems.append(
            f"[CASE_COLLISION] {first_c!r} and {second_c!r} collide on case-insensitive filesystems"
        )

    lean_paths.sort(key=lambda item: item[0])
    file_count = len(lean_paths)

    if file_count == 0:
        if not any(p.startswith("[MISSING_ENTRY]") or p.startswith("[INVALID_ENTRY_PATH]") for p in problems):
            problems.append("[EMPTY_BUNDLE] bundle contains 0 .lean files")
    elif file_count > MAX_BUNDLE_FILES:
        problems.append(
            f"[TOO_MANY_FILES] bundle contains {file_count} .lean files (max allowed: {MAX_BUNDLE_FILES})"
        )

    if require_folder and file_count == 1:
        problems.append(
            "[SINGLE_FILE_NOT_FOLDER] folder submission (v=2) requires 2..64 .lean files "
            "(1 file uses the v=1 single-file submission route)"
        )

    # Auto-detect or verify canonical `#8181` entry `lean/Conjectures/<C>/<L>.lean`
    rel_set = {rel_f for rel_f, _ in lean_paths}
    if normalized_entry is None and entry is None and lean_paths:
        entry_candidates = [rel_f for rel_f, _ in lean_paths if ENTRY_PATH_RE.fullmatch(rel_f)]
        if len(entry_candidates) == 1:
            normalized_entry = entry_candidates[0]
        elif len(entry_candidates) == 0:
            sample = lean_paths[0][0]
            problems.append(
                f"[INVALID_BUNDLE_LAYOUT] no valid #8181 entry `lean/Conjectures/<C>/<L>.lean` found "
                f"(saw {sample!r}); stage files under `lean/Conjectures/<C>/<L>.lean` and "
                "`lean/Conjectures/<C>/<L>/**/*.lean` with PascalCase `[A-Z][A-Za-z0-9]*` segments"
            )
        else:
            problems.append(
                f"[MULTIPLE_ENTRIES] found multiple top-level entry files ({', '.join(entry_candidates)}); "
                "a #8181 submission must have exactly one `lean/Conjectures/<C>/<L>.lean` entry and "
                "place all helpers under `lean/Conjectures/<C>/<L>/**`"
            )
    elif normalized_entry is not None and lean_paths and normalized_entry not in rel_set:
        problems.append(f"[MISSING_ENTRY] entry file {normalized_entry!r} was not found in bundle")

    # Enforce `bundle_path_valid(rel_f, normalized_entry)` on EVERY `.lean` file!
    if normalized_entry is not None:
        helper_prefix = normalized_entry[:-5] + "/"
        for rel_f, _ in lean_paths:
            if not bundle_path_valid(rel_f, normalized_entry):
                if not BUNDLE_PATH_RE.fullmatch(rel_f):
                    problems.append(
                        f"[INVALID_BUNDLE_PATH] {rel_f!r} violates #8181 path grammar "
                        "`lean/Conjectures/<C>/<L>[/<Helper>...].lean` (every segment must match `[A-Z][A-Za-z0-9]*`)"
                    )
                else:
                    problems.append(
                        f"[HELPER_OUTSIDE_ENTRY_DIR] {rel_f!r} is not inside the entry's same-name "
                        f"helper directory `{helper_prefix}**`"
                    )

    entry_module = module_of_bundle_path(normalized_entry) if normalized_entry else None

    raw_file_info: dict[str, dict[str, Any]] = {}
    total_bytes = 0
    total_work_lines = 0

    for rel_f, fpath in lean_paths:
        raw = fpath.read_bytes()
        size_b = len(raw)
        total_bytes += size_b
        file_sha = hashlib.sha256(raw).hexdigest()

        if size_b == 0:
            problems.append(f"[EMPTY_FILE] {rel_f}: .lean file must be non-empty (>= 1 byte)")
            continue
        if size_b > MAX_FILE_BYTES:
            problems.append(
                f"[FILE_TOO_LARGE] {rel_f}: {size_b:,d} bytes exceeds per-file 2 MiB limit ({MAX_FILE_BYTES:,d} B)"
            )

        if b"\x00" in raw:
            problems.append(f"[CONTROL_CHAR] {rel_f}: contains NUL byte(s)")
            continue
        if b"\r" in raw:
            problems.append(f"[CRLF_LINE_ENDINGS] {rel_f}: contains CR/CRLF line endings (strict LF required)")

        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            problems.append(f"[INVALID_UTF8] {rel_f}: invalid UTF-8 encoding ({exc})")
            continue

        norm_text = text.replace("\r\n", "\n").replace("\r", "\n")
        no_nl = norm_text.replace("\n", "")
        ctrl_m = CONTROL_CHAR_RE.search(no_nl)
        if ctrl_m:
            cp = f"U+{ord(ctrl_m.group(0)):04X}"
            problems.append(f"[CONTROL_CHAR] {rel_f}: contains control character {cp}")

        for tm in TROJAN_UNICODE_RE.finditer(norm_text):
            line_no = norm_text.count("\n", 0, tm.start()) + 1
            cp = f"U+{ord(tm.group(0)):04X}"
            problems.append(f"[TROJAN_UNICODE] {rel_f}:{line_no} contains invisible/BOM/bidi character {cp}")

        clean_text = strip_lean_comments_and_strings(norm_text)

        # Soundness & dangerous-token check on stripped executable Lean code
        clean_without_limits = ALLOWED_LIMIT_SET_OPTION_RE.sub(" ", clean_text)
        for fm in FORBIDDEN_BUNDLE_LEAN_RE.finditer(clean_without_limits):
            line_no = clean_without_limits.count("\n", 0, fm.start()) + 1
            tok = fm.group(0).strip()
            problems.append(f"[FORBIDDEN_TOKEN] {rel_f}:{line_no} contains forbidden token {tok!r}")

        # Warn when raw text contains `"`, `«»`, or forbidden words inside comments that upstream
        # `outside-guard.mjs::checkPlain` (which deliberately does not strip comments) will reject.
        raw_without_limits = ALLOWED_LIMIT_SET_OPTION_RE.sub(" ", norm_text)
        if '"' in raw_without_limits or "\u00ab" in raw_without_limits or "\u00bb" in raw_without_limits:
            warnings.append(
                f"[OUTSIDE_GUARD_RAW_TEXT] {rel_f}: contains string quotes or guillemets (`«»`), "
                "which upstream `outside-guard.mjs` refuses in proof submissions"
            )
        else:
            raw_forb = FORBIDDEN_BUNDLE_LEAN_RE.search(raw_without_limits)
            if raw_forb and not FORBIDDEN_BUNDLE_LEAN_RE.search(clean_without_limits):
                ln_raw = raw_without_limits.count("\n", 0, raw_forb.start()) + 1
                warnings.append(
                    f"[OUTSIDE_GUARD_RAW_TEXT] {rel_f}:{ln_raw} mentions {raw_forb.group(0)!r} inside a comment; "
                    "reword the comment before submitting because `outside-guard.mjs` scans raw proof text"
                )

        header_imps, post_imps, work_ln = _scan_plain_imports(norm_text, clean_text)
        for late_ln, preview in post_imps:
            problems.append(
                f"[POST_HEADER_IMPORT] {rel_f}:{late_ln} contains the word `import` after the top-of-file "
                f"import lines ({preview!r}); `outside-guard.mjs` requires plain top-level import lines only"
            )

        if normalized_entry is not None and rel_f == normalized_entry:
            has_entry_thm = any(
                ENTRY_THEOREM_LINE_RE.match(raw_ln) for raw_ln in norm_text.splitlines()
            )
            if not has_entry_thm:
                problems.append(
                    f"[MISSING_ENTRY_THEOREM] {rel_f}: entry module must declare at least one `theorem`"
                )

        total_work_lines += work_ln
        raw_file_info[rel_f] = {
            "sha256": file_sha,
            "size_bytes": size_b,
            "lines": len(norm_text.splitlines()),
            "work_lines": work_ln,
            "header_imports": header_imps,
        }

    if total_bytes > MAX_BUNDLE_BYTES:
        problems.append(
            f"[BUNDLE_TOO_LARGE] total .lean size is {total_bytes:,d} bytes "
            f"(exceeds 8 MiB limit of {MAX_BUNDLE_BYTES:,d} bytes)"
        )

    valid_rels = sorted(raw_file_info.keys())
    rel_to_mod: dict[str, str] = {}
    mod_to_rel: dict[str, str] = {}
    for rel_f in valid_rels:
        mod_name = module_of_bundle_path(rel_f)
        rel_to_mod[rel_f] = mod_name
        if mod_name in mod_to_rel:
            problems.append(
                f"[DUPLICATE_MODULE] {rel_f} and {mod_to_rel[mod_name]} both map to module {mod_name!r}"
            )
        else:
            mod_to_rel[mod_name] = rel_f

    bundle_modules = sorted(mod_to_rel.keys())
    bundle_mod_set = set(bundle_modules)

    intra_deps: dict[str, list[str]] = {}
    direct_community_deps: set[str] = set()
    all_toolchain_deps: set[str] = set()
    all_base_deps: set[str] = set()
    grh_deps: set[str] = set()
    records_by_mod: dict[str, BundleFileRecord] = {}

    for rel_f in valid_rels:
        mod_name = rel_to_mod[rel_f]
        info = raw_file_info[rel_f]
        intra_list: list[str] = []
        tc_list: list[str] = []
        base_list: list[str] = []
        comm_list: list[str] = []

        for imp in info["header_imports"]:
            if imp in bundle_mod_set:
                intra_list.append(imp)
            elif entry_module and (imp == entry_module or imp.startswith(entry_module + ".")):
                problems.append(
                    f"[MISSING_BUNDLE_HELPER] {rel_f} imports intra-entry helper {imp!r}, "
                    f"which is missing from `{normalized_entry[:-5]}/**`"
                )
            elif _is_toolchain_import(imp):
                tc_list.append(imp)
                all_toolchain_deps.add(imp)
            elif BASE_PROJECT_ROOT_RE.fullmatch(imp):
                base_list.append(imp)
                all_base_deps.add(imp)
                if _is_grh_base_import(imp):
                    grh_deps.add(imp)
            elif imp == "Conjectures" or imp.startswith("Conjectures."):
                if not COMMUNITY_MODULE_RE.fullmatch(imp):
                    problems.append(
                        f"[INVALID_OUTSIDE_IMPORT] {rel_f} imports malformed community module {imp!r} "
                        "(must match `Conjectures.<Problem>.<Lemma>[.<Helper>...]` with PascalCase segments)"
                    )
                else:
                    comm_list.append(imp)
                    direct_community_deps.add(imp)
            else:
                problems.append(
                    f"[DISALLOWED_IMPORT_ROOT] {rel_f} imports {imp!r} (only intra-bundle helpers, "
                    "`Mathlib.*`, pinned GRH/base roots, and `Conjectures.*` modules are permitted)"
                )

        intra_deps[mod_name] = intra_list
        records_by_mod[mod_name] = BundleFileRecord(
            rel_path=rel_f,
            module=mod_name,
            sha256=info["sha256"],
            size_bytes=info["size_bytes"],
            lines=info["lines"],
            work_lines=info["work_lines"],
            header_imports=info["header_imports"],
            intra_imports=intra_list,
            external_toolchain_imports=tc_list,
            external_base_imports=base_list,
            external_community_imports=comm_list,
        )

    if checkout:
        closure_community, closure_complete = _compute_transitive_outside_closure(
            direct_community_deps, bundle_mod_set, bundle_dir, problems
        )
    else:
        closure_community = sorted(direct_community_deps)
        closure_complete = len(direct_community_deps) == 0

    if len(closure_community) > MAX_COMMUNITY_DEPS:
        scope_kind = "transitive" if (checkout and closure_complete) else "direct"
        problems.append(
            f"[TOO_MANY_COMMUNITY_DEPS] bundle requires {len(closure_community)} {scope_kind} external "
            f"`Conjectures.*` modules (max allowed by #8181: {MAX_COMMUNITY_DEPS})"
        )

    waves, critical_path, cyclic_nodes = _compute_waves_and_critical_path(bundle_modules, intra_deps)
    if cyclic_nodes:
        cycle_trace = _find_cycle_trace(cyclic_nodes, intra_deps)
        trace_str = " -> ".join(cycle_trace) if cycle_trace else ", ".join(cyclic_nodes)
        problems.append(f"[IMPORT_CYCLE] intra-bundle import cycle detected: {trace_str}")

    if entry_module is not None and entry_module in bundle_mod_set:
        reachable: set[str] = {entry_module}
        q: deque[str] = deque([entry_module])
        while q:
            cur_m = q.popleft()
            for dep in intra_deps.get(cur_m, []):
                if dep not in reachable:
                    reachable.add(dep)
                    q.append(dep)
        unreachable = sorted(bundle_mod_set - reachable)
        if unreachable:
            unreach_desc = ", ".join(f"{u} ({mod_to_rel[u]})" for u in unreachable)
            problems.append(
                f"[UNREACHABLE_MODULE] helper module(s) not transitively imported by entry "
                f"{entry_module!r}: {unreach_desc}"
            )

    topo_order = [m for wave in waves for m in wave]
    wave_index_by_mod: dict[str, int] = {}
    for w_idx, w_mods in enumerate(waves):
        for m in w_mods:
            wave_index_by_mod[m] = w_idx

    parallelism_ratio = round(len(bundle_modules) / len(waves), 2) if waves else 0.0
    submission_mode = (
        "v2_folder" if file_count >= 2 else ("v1_single_file" if file_count == 1 else "empty")
    )

    files_payload: list[dict[str, Any]] = []
    for rel_f in valid_rels:
        mod_name = rel_to_mod[rel_f]
        rec = records_by_mod[mod_name]
        files_payload.append(
            {
                "path": rec.rel_path,
                "module": rec.module,
                "sha256": rec.sha256,
                "bytes": rec.size_bytes,
                "lines": rec.lines,
                "work_lines": rec.work_lines,
                "wave": wave_index_by_mod.get(mod_name, -1),
                "intra_imports": rec.intra_imports,
                "external_imports": sorted(
                    set(rec.external_toolchain_imports)
                    | set(rec.external_base_imports)
                    | set(rec.external_community_imports)
                ),
            }
        )

    canon_sha256 = (
        hashlib.sha256(canonical_manifest_bytes(files_payload)).hexdigest()
        if file_count >= 2
        else (files_payload[0]["sha256"] if len(files_payload) == 1 else "")
    )

    return {
        "valid": len(problems) == 0,
        "submission_mode": submission_mode,
        "entry_module": entry_module,
        "entry_path": normalized_entry or "",
        "source_sha256": canon_sha256,
        "total_files": file_count,
        "total_bytes": total_bytes,
        "max_files": MAX_BUNDLE_FILES,
        "max_file_bytes": MAX_FILE_BYTES,
        "max_bytes": MAX_BUNDLE_BYTES,
        "total_work_lines": total_work_lines,
        "critical_path_depth": len(waves),
        "critical_path_modules": critical_path,
        "parallelism_ratio": parallelism_ratio,
        "topological_order": topo_order,
        "waves": waves,
        "direct_community_imports": sorted(direct_community_deps),
        "external_community_imports": closure_community,
        "external_community_count": len(closure_community),
        "external_community_closure_complete": closure_complete,
        "max_community_deps": MAX_COMMUNITY_DEPS,
        "external_base_imports": sorted(all_base_deps),
        "grh_imports": sorted(grh_deps),
        "external_toolchain_imports": sorted(all_toolchain_deps),
        "files": files_payload,
        "problems": problems,
        "warnings": warnings,
    }


def _format_validate(res: dict[str, Any]) -> str:
    status = "PASS" if res["valid"] else "FAIL"
    mode = res.get("submission_mode", "unknown")
    lines = [
        (
            f"[{status}] #8181 Bundle Validation ({mode}): "
            f"files={res.get('total_files', 0)}/{MAX_BUNDLE_FILES}, "
            f"bytes={res.get('total_bytes', 0):,d}/{MAX_BUNDLE_BYTES:,d} (per-file <= 2 MiB), "
            f"community_deps={res.get('external_community_count', 0)}/{MAX_COMMUNITY_DEPS}, "
            f"entry={res.get('entry_module') or '<none>'}"
        )
    ]
    if res.get("source_sha256"):
        lines.append(f"  Ticket source_sha256: {res['source_sha256']}")
    if res.get("waves"):
        lines.append(
            f"  Build Waves: depth={res['critical_path_depth']}, "
            f"parallelism={res['parallelism_ratio']:.2f}x, "
            f"work_lines={res['total_work_lines']}"
        )
        for idx, w in enumerate(res["waves"]):
            lines.append(f"    Wave {idx}: {', '.join(w)}")
    for warn in res.get("warnings", []):
        lines.append(f"  WARN: {warn}")
    for prob in res.get("problems", []):
        lines.append(f"  ERROR: {prob}")
    if res["valid"]:
        lines.append(
            "  Next: commit the entry + helper directory on your task branch and submit via "
            "the official `goldbach` CLI (`goldbach-web#26`, GBDL v2 upload ticket)."
        )
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Offline pre-submission validator for goldbach-proofs#8181 proof folders. "
            "Actual GBDL v2 packing and v=2 ticket upload are performed by the official goldbach-web CLI."
        )
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_val = sub.add_parser(
        "validate",
        help="Validate a staged folder or task checkout against #8181 layout, DAG, and closure rules.",
    )
    p_val.add_argument(
        "bundle_dir",
        type=Path,
        help="Staged bundle root (containing lean/Conjectures/<C>/<L>.lean + helpers) or repo root with --checkout.",
    )
    p_val.add_argument(
        "--entry",
        type=str,
        default=None,
        help="Entry path `lean/Conjectures/<C>/<L>.lean` or module `Conjectures.<C>.<L>`.",
    )
    p_val.add_argument(
        "--checkout",
        action="store_true",
        help="Treat bundle_dir as a full goldbach-proofs checkout and scope validation to --entry and its helper dir.",
    )
    p_val.add_argument(
        "--require-folder",
        action="store_true",
        help="Require at least 2 files (v=2 folder submission; reject single-file v=1 layout).",
    )
    p_val.add_argument("--json", action="store_true", help="Emit deterministic JSON validation report.")

    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "validate":
            res = validate_bundle(
                args.bundle_dir,
                entry=args.entry,
                checkout=args.checkout,
                require_folder=args.require_folder,
            )
            if args.json:
                _safe_print(json.dumps(res, indent=2))
            else:
                _safe_print(_format_validate(res))
            return 0 if res["valid"] else 1
    except (FileNotFoundError, NotADirectoryError, ValueError, OSError) as exc:
        _safe_print(f"ERROR: {exc}", stream=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
