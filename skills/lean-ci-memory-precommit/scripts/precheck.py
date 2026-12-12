#!/usr/bin/env python3
"""Static pre-commit memory and elaboration safety scan for Lean 4 files.

No Lean process is started. Checks major general Lean 4 memory, stack-overflow,
and elaboration pitfalls:
  - raising `exponentiation.threshold` (MetaM whnf OOM)
  - closed `1 <<< N` / `Nat.shiftLeft 1 N` with large N (especially in def/abbrev)
  - closed `b ^ N` (or power towers `a ^ b ^ c`) above Meta's default threshold 256
    outside `decide +kernel`
  - `set_option Elab.async false` (forces everything onto Linux 8 MiB main stack)
  - heavy `def`/`abbrev` returning `PLift` with inline `decide +kernel` / `reduce`
  - Mathlib `reduce; rfl` double traversal
  - many `decide +kernel` theorems (>= 8) with no `PLift` sync barrier
  - bare file-level `set_option maxHeartbeats` (ERROR), huge scoped `maxHeartbeats`
    (>= 800,000 or 0 = unlimited, WARN), and huge `maxRecDepth` (>= 10,000, WARN)
  - giant hex literals and >4,300-digit decimal literals (memory & .olean bloat)
  - monolithic `theorem`/`lemma` proof bodies (> `--max-thm-lines`, default 250)
    that serialize elaboration instead of leveraging `Elab.async` `private lemma` workers
  - top-level `import Mathlib` paired with >= 10 unbounded `simp`/`simpa`/`dsimp`/`aesop`
    calls (as opposed to `simp only [...]`)
  - direct GRH closure imports (`Main`, `New.*`, `Conjectures.Goldbach.Main`,
    `TwistedPrimeSumGRH.*`; WARN by default, ERROR under `--fast-track`)

Attribution:
  Original memory/stack gate authored in PR #310 (`@kingsznhone`).
  Extended in PR #308 (`@YiMing-N8S`) with full string/raw-string/char-literal
  comment stripping, Python 3.11+ giant-numeral parsing guards, multi-file/JSON
  support, and non-overlapping `monolithic-proof`, `broad-mathlib-simp`, and
  `grh-import` checks.

Exit code 1 on any ERROR (0 otherwise; 2 on CLI/IO usage error).

Usage:
  python -B precheck.py PROOF.lean [MORE_PATHS...] [--fast-track] [--max-thm-lines 250] [--json]
"""
from __future__ import annotations

import argparse
import bisect
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

META_EXP_THRESHOLD = 256  # Lean's default exponentiation.threshold
BIG_EXP_ERROR = 1 << 20
HEX_TOTAL_ERROR = 10 * 1024 * 1024
HEX_SINGLE_WARN = 64 * 1024
DEC_GIANT_DIGITS_WARN = 4300  # Python 3.11+ default str-to-int digit limit & giant literal signal
SAFE_PARSE_CAP = 10**18

DEFAULT_MAX_THM_LINES = 250
DEFAULT_UNBOUNDED_SIMP_MIN = 10

SKIP_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules", "build"}

# Backward-compatible module-level findings populated by `scan(path)`.
findings: list[tuple[str, str, str]] = []

_CMD_LINE_RE = re.compile(
    r"^[ \t]*"
    r"(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|example|instance|structure|inductive|class|axiom|opaque"
    r"|namespace|section|mutual|end|variable|universe|open|export|set_option|attribute"
    r"|notation|prefix|infix|infixl|infixr|postfix|syntax|macro|macro_rules|elab|elab_rules"
    r"|#check|#print|#eval|#reduce|#synth)\b"
)

_DECL_HEAD_RE = re.compile(
    r"^[ \t]*"
    r"(?:@\[[^\]]*\][ \t]*)*"
    r"((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*)"
    r"(theorem|lemma|def|abbrev|example|instance|structure|inductive)\b"
    r"(?:[ \t]+([^\s:(\[{]+))?"
)

_ATTR_BLOCK_RE = re.compile(r"@\[[^\]]*\]")

_POW_RE = re.compile(r"(?<![\w.])([0-9][0-9_]*)\s*\)?\s*\^\s*\(?\s*([0-9][0-9_]*)\b")
_TOWER_POW_RE = re.compile(
    r"(?<![\w.])([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\b"
)
_SHL_RE = re.compile(
    r"(?:(?<![\w.])1\s*<<<\s*|Nat\.shiftLeft\s+1\s+)\(?([0-9][0-9_]*)\)?"
)

_BARE_FILE_HEARTBEATS_RE = re.compile(
    r"(?m)^\s*set_option\s+(?:synthInstance\.)?maxHeartbeats\s+([0-9][0-9_]*)\s*$"
)
_SCOPED_HEARTBEATS_RE = re.compile(
    r"\bset_option\s+(maxHeartbeats|synthInstance\.maxHeartbeats)\s+([0-9][0-9_]*)\s+in\b"
)
_RECDEPTH_RE = re.compile(r"\bset_option\s+maxRecDepth\s+([0-9][0-9_]*)\b")

_UNBOUNDED_SIMP_RE = re.compile(
    r"(?<![.\w'])(?:simp|simpa|dsimp)\b"
    r"(?!(?:\s*\+[A-Za-z0-9_]+|\s*\([^()\n]*\))*\s+only\b)"
)
_AESOP_RE = re.compile(r"(?<![.\w'])aesop\b")
_DEC_LITERAL_RE = re.compile(r"(?<![\w.])([0-9][0-9_]{4299,})\b")


def _positive_int(text: str) -> int:
    if len(text.strip()) > 18:
        raise argparse.ArgumentTypeError("integer argument too large")
    try:
        val = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected integer, got {text!r}") from exc
    if val <= 0:
        raise argparse.ArgumentTypeError(f"expected positive integer, got {val}")
    return val


def _safe_parse_nat(raw: str, *, cap: int = SAFE_PARSE_CAP) -> tuple[int, bool]:
    """Parse a non-negative Lean decimal numeral without hitting Python 3.11+ 4,300-digit ValueError.

    Returns `(value_capped, saturated)`. Never passes >18 significant digits to `int()`.
    """
    digits = raw.replace("_", "")
    if not digits or not digits.isdigit():
        return 0, False
    sig = digits.lstrip("0")
    if not sig:
        return 0, False
    if len(sig) > 18:
        return cap, True
    val = int(sig)
    if val > cap:
        return cap, True
    return val, False


def _char_literal_end(src: str, i: int) -> int | None:
    """Return index past a Lean character literal starting at `i`, or None if `'` is an ident suffix."""
    n = len(src)
    j = i + 1
    if j >= n:
        return None
    if src[j] == "\\":
        j += 2
        if j - 1 < n and src[j - 1] == "u" and j < n and src[j] == "{":
            close = src.find("}", j + 1)
            if close == -1:
                return None
            j = close + 1
    else:
        if src[j] in ("'", "\n"):
            return None
        j += 1
    return j + 1 if j < n and src[j] == "'" else None


def _raw_string_end(src: str, i: int) -> int | None:
    """Return index past a Lean raw string literal (`r"..."`, `r#"..."#`), or None."""
    if src[i] != "r":
        return None
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'!?."):
        return None
    n = len(src)
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j >= n or src[j] != '"':
        return None
    hashes = j - i - 1
    closing = '"' + "#" * hashes
    end = src.find(closing, j + 1)
    if end == -1:
        return None
    return end + len(closing)


def _is_interpolated_quote(src: str, i: int) -> bool:
    return i >= 2 and src[i - 1] == "!" and (src[i - 2].isalnum() or src[i - 2] in "_'?")


def strip_lean_comments_and_strings(src: str) -> str:
    """Blank out Lean 4 `--` and nested `/- ... -/` comments plus string/char literals, keeping line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    str_interp = False
    interp_stack: list[int] = []

    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif str_interp and src[i] == "{":
                interp_stack.append(1)
                in_str = False
                str_interp = False
                out.append("{")
                i += 1
            elif src[i] == '"':
                in_str = False
                str_interp = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == "\u00ab":
                close = src.find("\u00bb", i + 1)
                if close == -1:
                    out.append(src[i])
                    i += 1
                else:
                    inner = src[i + 1 : close]
                    out.append(
                        "".join(ch if (ch.isalnum() or ch in "_.\n") else "_" for ch in inner)
                    )
                    i = close + 1
            elif src[i] == "r":
                raw_end = _raw_string_end(src, i)
                if raw_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append('r""')
                    out.append("\n" * src.count("\n", i, raw_end))
                    i = raw_end
            elif src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'!?")):
                char_end = _char_literal_end(src, i)
                if char_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append("''")
                    i = char_end
            elif src[i] == '"':
                in_str = True
                str_interp = _is_interpolated_quote(src, i)
                out.append('""')
                i += 1
            elif interp_stack and src[i] == "{":
                interp_stack[-1] += 1
                out.append("{")
                i += 1
            elif interp_stack and src[i] == "}":
                interp_stack[-1] -= 1
                out.append("}")
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_str = True
                    str_interp = True
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


# Backward-compatible alias used by callers referencing `#310` `strip_comments`.
strip_comments = strip_lean_comments_and_strings


def parse_lean_imports(clean_src: str) -> list[tuple[str, int]]:
    """Return `(module_name, line_no)` for direct header imports in `clean_src`."""
    imports: list[tuple[str, int]] = []
    for line_no, line in enumerate(clean_src.splitlines(), start=1):
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] == "public" and len(tokens) >= 2 and tokens[1] == "import":
            for mod in tokens[2:]:
                imports.append((mod, line_no))
            continue
        if tokens[0] != "import":
            break
        for mod in tokens[1:]:
            imports.append((mod, line_no))
    return imports


def _is_grh_closure_import(module_name: str) -> bool:
    return (
        module_name == "Main"
        or module_name == "New"
        or module_name.startswith("New.")
        or module_name == "Conjectures.Goldbach.Main"
        or module_name.startswith("Conjectures.Goldbach.Main.")
        or module_name == "TwistedPrimeSumGRH"
        or module_name.startswith("TwistedPrimeSumGRH.")
    )


def _find_top_level_assign(decl_text: str) -> int | None:
    depth = 0
    i = 0
    n = len(decl_text)
    while i < n:
        ch = decl_text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and decl_text[i : i + 2] == ":=":
            return i
        i += 1
    return None


def _scan_theorem_body_spans(clean_src: str) -> list[tuple[str, str, int, int, int]]:
    """Return `(kind, name, start_line, body_start_line, end_line)` for top-level theorems/lemmas."""
    lines = clean_src.splitlines(keepends=True)
    if not lines:
        return []
    offsets: list[int] = []
    acc = 0
    for ln in lines:
        offsets.append(acc)
        acc += len(ln)

    boundaries: list[tuple[int, str]] = []
    for idx, ln in enumerate(lines):
        m = _CMD_LINE_RE.match(ln)
        if m:
            indent = len(ln) - len(ln.lstrip(" \t"))
            kw = m.group(1)
            if indent > 2 and kw in ("open", "set_option", "variable"):
                continue
            boundaries.append((idx, kw))

    out: list[tuple[str, str, int, int, int]] = []
    for b_idx, (start_idx, kw) in enumerate(boundaries):
        if kw not in ("theorem", "lemma"):
            continue
        next_idx = boundaries[b_idx + 1][0] if b_idx + 1 < len(boundaries) else len(lines)
        end_idx = next_idx - 1
        while end_idx > start_idx and not lines[end_idx].strip():
            end_idx -= 1

        head_m = _DECL_HEAD_RE.match(lines[start_idx])
        name = (head_m.group(3) if head_m and head_m.group(3) else f"<{kw}@{start_idx + 1}>")
        decl_slice = clean_src[offsets[start_idx] : offsets[end_idx] + len(lines[end_idx])]
        assign_off = _find_top_level_assign(decl_slice)
        body_start_line = (
            start_idx + 1 + decl_slice[:assign_off].count("\n")
            if assign_off is not None
            else start_idx + 1
        )
        out.append((kw, name, start_idx + 1, body_start_line, end_idx + 1))
    return out


def scan_source(
    raw: str,
    *,
    max_thm_lines: int = DEFAULT_MAX_THM_LINES,
    fast_track: bool = False,
    unbounded_simp_min: int = DEFAULT_UNBOUNDED_SIMP_MIN,
) -> list[tuple[str, str, str]]:
    """Scan a single Lean 4 source string and return `[(severity, tag, message), ...]`."""
    local_findings: list[tuple[str, str, str]] = []

    def _emit(sev: str, tag: str, msg: str) -> None:
        local_findings.append((sev, tag, msg))

    norm = raw.replace("\r\n", "\n").replace("\r", "\n")
    code = strip_lean_comments_and_strings(norm)
    lines = code.split("\n")
    line_starts = [0] + [idx + 1 for idx, ch in enumerate(code) if ch == "\n"]

    # ---- exponent / shift unfolding & PLift main-stack hazards ----------------
    cur_kind = ""
    in_plift_def = False
    plift_warned = False
    pow_hits: dict[str, list[int]] = {}

    for i, ln in enumerate(lines, 1):
        dm = _DECL_HEAD_RE.match(ln)
        if dm:
            cur_kind = dm.group(2)
            in_plift_def = cur_kind in ("def", "abbrev") and bool(re.search(r":\s*PLift\b", ln))
            plift_warned = False
        elif cur_kind in ("def", "abbrev") and not in_plift_def and re.search(r":\s*PLift\b", ln):
            in_plift_def = True

        if in_plift_def and not plift_warned and (
            re.search(r"\bdecide\s*\+\s*kernel\b", ln)
            or re.search(r"(?<![\w.])reduce(?![\w'])", ln)
        ):
            _emit(
                "WARN",
                "heavy-plift",
                f"L{i}: `def`/`abbrev` returning PLift runs decide +kernel / reduce on the main thread "
                "(8 MiB stack on Linux); move heavy checks into `theorem` workers and keep PLift barriers shallow",
            )
            plift_warned = True

        kernel_line = bool(re.search(r"\bdecide\s*\+\s*kernel\b", ln))

        tower_spans: list[tuple[int, int]] = []
        for tm in _TOWER_POW_RE.finditer(ln):
            base_v, _ = _safe_parse_nat(tm.group(1))
            mid_v, mid_sat = _safe_parse_nat(tm.group(2))
            top_v, top_sat = _safe_parse_nat(tm.group(3))
            if base_v >= 2 and mid_v >= 2 and top_v >= 2 and not kernel_line:
                eff_exp = SAFE_PARSE_CAP if (mid_sat or top_sat or top_v >= 60) else (mid_v ** top_v)
                if eff_exp > META_EXP_THRESHOLD:
                    tower_spans.append(tm.span())
                    label = f"{tm.group(2)}^{tm.group(3)}"
                    pow_hits.setdefault(label, []).append(i)

        for pm in _POW_RE.finditer(ln):
            if any(s <= pm.start() < e_sp for s, e_sp in tower_spans):
                continue
            base_v, base_sat = _safe_parse_nat(pm.group(1))
            exp_v, exp_sat = _safe_parse_nat(pm.group(2))
            if (base_v >= 2 or base_sat) and (exp_sat or exp_v > META_EXP_THRESHOLD) and not kernel_line:
                label = f">{SAFE_PARSE_CAP}" if exp_sat else str(exp_v)
                pow_hits.setdefault(label, []).append(i)

        for sm in _SHL_RE.finditer(ln):
            shift_v, shift_sat = _safe_parse_nat(sm.group(1))
            if shift_sat or shift_v > META_EXP_THRESHOLD * 4:
                in_def = cur_kind in ("def", "abbrev", "instance")
                is_err = in_def and (shift_sat or shift_v >= BIG_EXP_ERROR)
                disp = f">{SAFE_PARSE_CAP}" if shift_sat else str(shift_v)
                _emit(
                    "ERROR" if is_err else "WARN",
                    "shl-literal",
                    f"L{i}: closed `1 <<< {disp}` inside {cur_kind or 'top level'}; "
                    + (
                        "make the shift exponent a parameter instead of a closed literal"
                        if in_def
                        else "keep it symbolic, never let simp/norm_num/whnf evaluate it"
                    ),
                )

    for exp_label, line_list in sorted(pow_hits.items(), key=lambda kv: (kv[1][0], kv[0])):
        _emit(
            "WARN",
            "pow-literal",
            f"closed power with exponent {exp_label} x{len(line_list)} (first L{line_list[0]}); stays safe only "
            f"while Meta's threshold ({META_EXP_THRESHOLD}) keeps it symbolic - never evaluate with "
            "simp/norm_num/omega (if moved into `decide +kernel` theorems, pair batches >= 8 with a shallow PLift barrier)",
        )

    # ---- options & stack / runaway-whnf traps ---------------------------------
    if re.search(r"\bset_option\s+exponentiation\.threshold\b", code):
        _emit(
            "ERROR",
            "exp-threshold",
            "never raise exponentiation.threshold: whnf/simp/norm_num will materialise huge powers into m_whnf_cache",
        )
    if _BARE_FILE_HEARTBEATS_RE.search(code):
        _emit(
            "ERROR",
            "heartbeats",
            "bare file-level set_option maxHeartbeats (use `set_option maxHeartbeats N in` per declaration)",
        )
    for hm in _SCOPED_HEARTBEATS_RE.finditer(code):
        opt_name = hm.group(1)
        hb_val, hb_sat = _safe_parse_nat(hm.group(2))
        if hb_val == 0 or hb_sat or hb_val >= 800_000:
            ln_no = bisect.bisect_right(line_starts, hm.start())
            note = " (0 disables heartbeat limit completely)" if hb_val == 0 and not hb_sat else ""
            _emit(
                "WARN",
                "heartbeats-high",
                f"L{ln_no}: scoped `set_option {opt_name} {hm.group(2)} in`{note} may mask runaway whnf/simp unification",
            )
    for rm in _RECDEPTH_RE.finditer(code):
        rd_val, rd_sat = _safe_parse_nat(rm.group(1))
        if rd_sat or rd_val >= 10_000:
            ln_no = bisect.bisect_right(line_starts, rm.start())
            _emit(
                "WARN",
                "recdepth",
                f"L{ln_no}: large `set_option maxRecDepth {rm.group(1)}` can turn a runaway whnf into a stack overflow",
            )
    if re.search(r"\bset_option\s+Elab\.async\s+false\b", code):
        _emit(
            "ERROR",
            "elab-async",
            "Elab.async false disables workers and runs everything on the 8 MiB Linux main stack",
        )

    # ---- giant hex & >4,300-digit decimal literals ----------------------------
    hex_runs = [len(m.group(0)) for m in re.finditer(r"0x[0-9a-fA-F_]+", code)]
    if hex_runs:
        total = sum(hex_runs)
        if total >= HEX_TOTAL_ERROR:
            _emit("ERROR", "hex-total", f"{total / 1048576:.1f} MiB of hex literals (bloats memory and .olean)")
        if max(hex_runs) >= HEX_SINGLE_WARN:
            _emit("WARN", "hex-single", f"largest hex literal {max(hex_runs):,} chars; compute it in-kernel instead")

    dec_runs = [
        (bisect.bisect_right(line_starts, m.start()), len(m.group(1).replace("_", "")))
        for m in _DEC_LITERAL_RE.finditer(code)
    ]
    dec_giant = [(ln_no, dlen) for ln_no, dlen in dec_runs if dlen >= DEC_GIANT_DIGITS_WARN]
    if dec_giant:
        max_ln, max_digits = max(dec_giant, key=lambda item: item[1])
        _emit(
            "WARN",
            "dec-single",
            f"L{max_ln}: giant decimal literal ({max_digits:,} digits >= {DEC_GIANT_DIGITS_WARN}); "
            "prefer compact chunked or in-kernel representations",
        )

    # ---- reduce; rfl double-traversal trap ------------------------------------
    for i, ln in enumerate(lines, 1):
        if re.search(r"(?<![\w.])reduce\s*;\s*rfl\b", ln) and not re.search(r"conv\s*=>\s*rhs\s*;\s*reduce\b", ln):
            _emit(
                "ERROR",
                "reduce-rfl",
                f"L{i}: Mathlib `reduce; rfl` double-traverses; use `decide +kernel` or `conv => rhs; reduce; try exact rfl`",
            )

    # ---- async kernel barrier hygiene -----------------------------------------
    dk = len(re.findall(r"\bdecide\s*\+\s*kernel\b", code))
    pl = len(re.findall(r"\bPLift\b", code))
    if dk >= 8 and pl == 0:
        _emit(
            "ERROR",
            "no-barrier",
            f"{dk} decide +kernel with no PLift barrier: multi-threaded async kernel burst can OOM",
        )
    else:
        _emit("PASS", "barrier", f"{dk} decide +kernel, {pl} PLift barrier mentions")

    # ---- header imports: GRH closure & broad Mathlib + unbounded simp ---------
    imports = parse_lean_imports(code)
    grh_mods = [mod for mod, _ in imports if _is_grh_closure_import(mod)]
    if grh_mods:
        first_ln = next(ln_no for mod, ln_no in imports if _is_grh_closure_import(mod))
        grh_sev = "ERROR" if fast_track else "WARN"
        _emit(
            grh_sev,
            "grh-import",
            f"L{first_ln}: imports GRH closure module(s) ({', '.join(grh_mods)}); pulls the full GRH "
            "dependency closure rather than the pure-Mathlib unconditional lane",
        )

    if any(mod == "Mathlib" for mod, _ in imports):
        no_attr = _ATTR_BLOCK_RE.sub(lambda m: "\n" * m.group(0).count("\n") + " ", code)
        unbounded_lines: list[int] = []
        for m in _UNBOUNDED_SIMP_RE.finditer(no_attr):
            unbounded_lines.append(bisect.bisect_right(line_starts, m.start()))
        for m in _AESOP_RE.finditer(no_attr):
            unbounded_lines.append(bisect.bisect_right(line_starts, m.start()))
        unbounded_lines.sort()
        if len(unbounded_lines) >= unbounded_simp_min:
            _emit(
                "WARN",
                "broad-mathlib-simp",
                f"broad `import Mathlib` paired with {len(unbounded_lines)} unbounded `simp`/`simpa`/`dsimp`/`aesop` "
                f"calls (first L{unbounded_lines[0]}); prefer `simp only [...]` and targeted `Mathlib.*` imports",
            )

    # ---- monolithic theorem/lemma proof bodies --------------------------------
    for kw, name, start_ln, body_ln, end_ln in _scan_theorem_body_spans(code):
        proof_lines = max(1, end_ln - body_ln + 1)
        if proof_lines > max_thm_lines:
            _emit(
                "WARN",
                "monolithic-proof",
                f"L{start_ln}-{end_ln}: `{kw} {name}` proof body spans {proof_lines} lines (> {max_thm_lines}); "
                "split intermediate `have` blocks into top-level `private lemma` declarations so `Elab.async` "
                "elaborates them concurrently across worker threads",
            )

    return local_findings


def scan(
    path: Path,
    *,
    max_thm_lines: int = DEFAULT_MAX_THM_LINES,
    fast_track: bool = False,
) -> list[tuple[str, str, str]]:
    """Scan a single `.lean` file, resetting and populating `findings` for backward compatibility."""
    raw = path.read_text(encoding="utf-8")
    res = scan_source(raw, max_thm_lines=max_thm_lines, fast_track=fast_track)
    findings.clear()
    findings.extend(res)
    return res


def collect_lean_files(paths: list[Path]) -> list[Path]:
    out: list[Path] = []
    seen: set[Path] = set()
    for p in paths:
        if not p.exists():
            raise FileNotFoundError(f"path does not exist: {p}")
        if p.is_file():
            if p.suffix != ".lean":
                raise ValueError(f"expected a .lean file or directory, got: {p}")
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                out.append(p)
        elif p.is_dir():
            for dirpath, dirnames, filenames in os.walk(p):
                dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
                for fname in sorted(filenames):
                    if fname.endswith(".lean"):
                        cand = Path(dirpath) / fname
                        rp = cand.resolve()
                        if rp not in seen:
                            seen.add(rp)
                            out.append(cand)
    return out


def _safe_print(text: str, *, stream: Any = None) -> None:
    out = sys.stdout if stream is None else stream
    enc = getattr(out, "encoding", None) or "utf-8"
    safe = text.encode(enc, errors="replace").decode(enc, errors="replace")
    print(safe, file=out)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Static pre-commit scan for major Lean 4 memory, stack, and elaboration pitfalls."
    )
    ap.add_argument("paths", nargs="+", type=Path, help="Lean file(s) or directory(ies) to scan.")
    ap.add_argument(
        "--max-thm-lines",
        type=_positive_int,
        default=DEFAULT_MAX_THM_LINES,
        help=f"Line threshold for monolithic-proof warning (default: {DEFAULT_MAX_THM_LINES}).",
    )
    ap.add_argument(
        "--fast-track",
        action="store_true",
        help="Escalate `grh-import` from WARN to ERROR for pure-Mathlib unconditional proof preflight.",
    )
    ap.add_argument("--json", action="store_true", help="Emit deterministic JSON report.")
    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        targets = collect_lean_files(list(args.paths))
    except (FileNotFoundError, ValueError, OSError) as exc:
        _safe_print(f"ERROR: {exc}", stream=sys.stderr)
        return 2

    if not targets:
        _safe_print("ERROR: no .lean files found in specified path(s)", stream=sys.stderr)
        return 2

    order = {"ERROR": 0, "WARN": 1, "PASS": 2}
    multi = len(targets) > 1
    json_files: list[dict[str, Any]] = []
    total_err = 0
    total_warn = 0
    human_lines: list[str] = []

    for fpath in targets:
        try:
            raw = fpath.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            _safe_print(f"ERROR: cannot read {fpath}: {exc}", stream=sys.stderr)
            return 2
        file_findings = scan_source(
            raw,
            max_thm_lines=args.max_thm_lines,
            fast_track=args.fast_track,
        )
        sorted_f = sorted(file_findings, key=lambda item: order.get(item[0], 9))
        n_err = sum(1 for item in sorted_f if item[0] == "ERROR")
        n_warn = sum(1 for item in sorted_f if item[0] == "WARN")
        total_err += n_err
        total_warn += n_warn
        label = fpath.as_posix()
        json_files.append(
            {
                "path": label,
                "errors": n_err,
                "warnings": n_warn,
                "findings": [
                    {"severity": sev, "tag": tag, "message": msg}
                    for sev, tag, msg in sorted_f
                ],
            }
        )
        prefix = f"{label}: " if multi else ""
        for sev, tag, msg in sorted_f:
            human_lines.append(f"[{sev:5s}] {prefix}{tag}: {msg}")

    if args.json:
        payload = {
            "files_scanned": len(targets),
            "errors": total_err,
            "warnings": total_warn,
            "config": {
                "max_thm_lines": args.max_thm_lines,
                "fast_track": args.fast_track,
            },
            "files": json_files,
        }
        _safe_print(json.dumps(payload, indent=2))
    else:
        for ln in human_lines:
            _safe_print(ln)
        _safe_print(f"precheck: {total_err} error(s), {total_warn} warning(s)")

    return 1 if total_err else 0


if __name__ == "__main__":
    raise SystemExit(main())
