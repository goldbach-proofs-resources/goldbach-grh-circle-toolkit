#!/usr/bin/env python3
"""Deterministic On-Demand Catalog Indexer & Attempt-Notes Summary CLI (`build_catalog_index.py`).

Builds a unified Markdown or JSON navigation view across:
  1. `docs/tool_catalog.json` + all drop-in shards `docs/catalog.d/*.json`
     (reusing `scripts/tool_catalog.py`);
  2. `docs/literature/index.d/*.json` (plus legacy `docs/literature/index.json` if present);
  3. `docs/attempts/index.d/*.md` + `docs/attempts/*.md` + `docs/attempts/<slug>/README.md`
     (reusing `scripts/distill_knowledge.py`);
  4. On-disk `.lean` module line counts, public symbol declarations, import-prefix scope,
     and catalogued local `GoldbachCircleToolkit.*` / `TwistedPrimeSumGRH.*` closure weight
     (reusing `scripts/check_tool_catalog.py`).

By default, prints Markdown to `stdout` (or JSON with `--json`) so no generated monolith
needs to be committed to Git. Pass `--out PATH` to write a local Markdown index file, and
`--check [--out PATH]` to verify an existing local file byte-for-byte.

Usage:
    python3 scripts/build_catalog_index.py [--root PATH] [--out PATH] [--check] [--json]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
for _p in (str(REPO_ROOT), str(SCRIPT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import check_tool_catalog as CTC  # noqa: E402
import distill_knowledge as DK  # noqa: E402
import tool_catalog as TC  # noqa: E402

DEFAULT_CHECK_OUT_REL = Path("docs") / "CATALOG_INDEX.md"

# ---------------------------------------------------------------------------
# 1. Eight Canonical Battlespace Categories & Stage Normalization Table
# ---------------------------------------------------------------------------

CANONICAL_CATEGORIES: tuple[tuple[str, str, str], ...] = (
    (
        "major_arcs_dirichlet_l",
        "Major Arcs, Dirichlet L-Functions & Explicit Formulas",
        "主弧、Dirichlet L 函数与显式公式",
    ),
    (
        "zeta_zeros_contours",
        "Zeta Zeros, Pair Correlation & Analytic Contours",
        "Zeta 零点密度、对关联与解析围道",
    ),
    (
        "minor_arcs_kuznetsov_expsums",
        "Minor Arcs, Bessel/Kuznetsov & Exponential Sums",
        "劣弧、Bessel/DI/Kuznetsov 与指数和",
    ),
    (
        "sieves_buchstab_primes",
        "Sieves, Buchstab Switching & Prime Counting",
        "筛法、陈氏切换与素数计数",
    ),
    (
        "polynomial_combinatorics_finite",
        "Polynomial Energy, Additive Combinatorics & Finite Kits",
        "多项式能量、加性组合与有限集工具",
    ),
    (
        "explicit_bounds_certs_guards",
        "Explicit Bounds, Certificates & Junk-Value Guards",
        "显式数值界、证书与病态命题守卫",
    ),
    (
        "automation_clis_infra",
        "Automation CLIs, Bundling & Verification Infrastructure",
        "自动化脚本、多文件打包与核验基建",
    ),
    (
        "literature_dead_ends",
        "Literature Digests & Attempt Notes Index",
        "文献精要与研究尝试记录索引",
    ),
)

CATEGORY_INDEX: dict[str, int] = {slug: idx for idx, (slug, _, _) in enumerate(CANONICAL_CATEGORIES)}
CATEGORY_META: dict[str, tuple[int, str, str]] = {
    slug: (idx + 1, en, zh) for idx, (slug, en, zh) in enumerate(CANONICAL_CATEGORIES)
}

# Base normalization mapping from raw catalog `stage` strings to canonical category slugs.
# Note: `residue` defaults to Category 5 (finite residue/congruence/fiber combinatorics),
# while analytical contour/zeta/circle/dispersion/sieve entries under `residue` are routed
# via explicit domain overrides and naming rules below.
STAGE_NORMALIZATION_MAP: dict[str, str] = {
    # Category 1: Major Arcs, Dirichlet L-Functions & Explicit Formulas
    "major-arc": "major_arcs_dirichlet_l",
    "major-arcs": "major_arcs_dirichlet_l",
    "major_arc": "major_arcs_dirichlet_l",
    "major_arcs": "major_arcs_dirichlet_l",
    "dirichlet-l": "major_arcs_dirichlet_l",
    "explicit-formula": "major_arcs_dirichlet_l",
    # Category 2: Zeta Zeros, Pair Correlation & Analytic Contours
    "zeta": "zeta_zeros_contours",
    "zeta-zeros": "zeta_zeros_contours",
    "pair-correlation": "zeta_zeros_contours",
    "contour": "zeta_zeros_contours",
    "contours": "zeta_zeros_contours",
    # Category 3: Minor Arcs, Bessel/Kuznetsov & Exponential Sums
    "minor-arc": "minor_arcs_kuznetsov_expsums",
    "minor-arcs": "minor_arcs_kuznetsov_expsums",
    "minor_arc": "minor_arcs_kuznetsov_expsums",
    "harmonic": "minor_arcs_kuznetsov_expsums",
    "exponential-sums": "minor_arcs_kuznetsov_expsums",
    "kuznetsov": "minor_arcs_kuznetsov_expsums",
    "dispersion": "minor_arcs_kuznetsov_expsums",
    # Category 4: Sieves, Buchstab Switching & Prime Counting
    "sieve": "sieves_buchstab_primes",
    "sieve-linnik": "sieves_buchstab_primes",
    "sieves": "sieves_buchstab_primes",
    "buchstab": "sieves_buchstab_primes",
    "prime-counting": "sieves_buchstab_primes",
    # Category 5: Polynomial Energy, Additive Combinatorics & Finite Kits
    "polynomial": "polynomial_combinatorics_finite",
    "polynomial-energy": "polynomial_combinatorics_finite",
    "combinatorics": "polynomial_combinatorics_finite",
    "additive-combinatorics": "polynomial_combinatorics_finite",
    "residue": "polynomial_combinatorics_finite",
    "finite": "polynomial_combinatorics_finite",
    "algebra": "polynomial_combinatorics_finite",
    # Category 6: Explicit Bounds, Certificates & Junk-Value Guards
    "explicit-bounds": "explicit_bounds_certs_guards",
    "certificates": "explicit_bounds_certs_guards",
    "guards": "explicit_bounds_certs_guards",
    "junk-values": "explicit_bounds_certs_guards",
    # Category 7: Automation CLIs, Bundling & Verification Infrastructure
    "verify": "automation_clis_infra",
    "assemble": "automation_clis_infra",
    "iterate": "automation_clis_infra",
    "discover": "automation_clis_infra",
    "orient": "automation_clis_infra",
    "prove": "automation_clis_infra",
    "tooling": "automation_clis_infra",
    "infra": "automation_clis_infra",
    # Category 8: Literature Digests & Attempt Notes Index
    "literature": "literature_dead_ends",
    "research-survey": "literature_dead_ends",
    "dead-ends": "literature_dead_ends",
    "attempts": "literature_dead_ends",
    "barriers": "literature_dead_ends",
    "research-audit": "literature_dead_ends",
    "cross-conjecture-audit": "literature_dead_ends",
}

ENTRY_CATEGORY_OVERRIDES: dict[str, str] = {
    # Category 1: Major Arcs, Dirichlet L-Functions & Explicit Formulas
    "TwistedPrimeSumGRH": "major_arcs_dirichlet_l",
    "MajorArcGRH": "major_arcs_dirichlet_l",
    "MajorArcDesk": "major_arcs_dirichlet_l",
    "MajorArcSingular": "major_arcs_dirichlet_l",
    "DirichletCharacterCountingKit": "major_arcs_dirichlet_l",
    "DirichletLRealNonvanishingKit": "major_arcs_dirichlet_l",
    "DirichletLRightHalfPlaneKit": "major_arcs_dirichlet_l",
    "DirichletLogDerivAveragingKit": "major_arcs_dirichlet_l",
    "DirichletMomentParityReductionKit": "major_arcs_dirichlet_l",
    "DirichletSeriesAbelTailKit": "major_arcs_dirichlet_l",
    "PlancherelMellinPrimeKit": "major_arcs_dirichlet_l",
    "RegularizedLSeriesMellinKit": "major_arcs_dirichlet_l",
    "TWISTED_PRIME_SUMS": "major_arcs_dirichlet_l",
    "MAJOR_ARCS_GRH": "major_arcs_dirichlet_l",
    "GRH_EXPLICIT_BOUNDS": "major_arcs_dirichlet_l",
    "MOD105_STEP_ENERGY_VERIFIED": "major_arcs_dirichlet_l",
    # Category 2: Zeta Zeros, Pair Correlation & Analytic Contours
    "AnalyticDiskDivisorLogDerivKit": "zeta_zeros_contours",
    "DigammaRealBoundsKit": "zeta_zeros_contours",
    "DiskTaylorCoeffKit": "zeta_zeros_contours",
    "GoldstonMontgomery1987Kit": "zeta_zeros_contours",
    "HardyLittlewoodPairCorrelationKit": "zeta_zeros_contours",
    "RectangularResidueContourKit": "zeta_zeros_contours",
    # Category 3: Minor Arcs, Bessel/Kuznetsov & Exponential Sums
    "ArithProgCircleKit": "minor_arcs_kuznetsov_expsums",
    "CongruenceVarianceCircleKit": "minor_arcs_kuznetsov_expsums",
    "FejerSpectralEnvelopeKit": "minor_arcs_kuznetsov_expsums",
    "FejerSpectralTransferKit": "minor_arcs_kuznetsov_expsums",
    "FiberGaussCircleKit": "minor_arcs_kuznetsov_expsums",
    "KloostermanDispersionKit": "minor_arcs_kuznetsov_expsums",
    "NonresonantNumeratorCountKit": "minor_arcs_kuznetsov_expsums",
    "ReflectedGcdStepKit": "minor_arcs_kuznetsov_expsums",
    "WeilDispersionKit": "minor_arcs_kuznetsov_expsums",
    # Category 4: Sieves, Buchstab Switching & Prime Counting
    "ApBlockSieveTrimKit": "sieves_buchstab_primes",
    "ArithmeticProgressionLogSumKit": "sieves_buchstab_primes",
    "BuchstabLevelKit": "sieves_buchstab_primes",
    "DepthConservationKit": "sieves_buchstab_primes",
    "ExplicitChebyshevMertensKit": "sieves_buchstab_primes",
    "PartialSummationKit": "sieves_buchstab_primes",
    "PrescribedResiduePacketsAC": "sieves_buchstab_primes",
    "ResidueClassMangoldtKit": "sieves_buchstab_primes",
    "TotientReciprocalTailKit": "sieves_buchstab_primes",
    "WindowCorrectionKit": "sieves_buchstab_primes",
    "MERTENS_PEER_LEARNING": "sieves_buchstab_primes",
    # Category 5: Polynomial Energy, Additive Combinatorics & Finite Kits
    "BinomialDescFactorialRatioKit": "polynomial_combinatorics_finite",
    "ChebyshevOperatorKit": "polynomial_combinatorics_finite",
    "ChebyshevPositiveApproximationKit": "polynomial_combinatorics_finite",
    "ChebyshevPositiveScalarKit": "polynomial_combinatorics_finite",
    "E4IntegralCollisionKit": "polynomial_combinatorics_finite",
    "FiniteCosetSpectralKit": "polynomial_combinatorics_finite",
    "FiniteCoverageKit": "polynomial_combinatorics_finite",
    "FiniteCoveringPigeonholeKit": "polynomial_combinatorics_finite",
    "FiniteFilterCardKit": "polynomial_combinatorics_finite",
    "FiniteIntervalMatchingKit": "polynomial_combinatorics_finite",
    "FiniteLayerCakeKit": "polynomial_combinatorics_finite",
    "GeneralQuadraticTripleCollisionKit": "polynomial_combinatorics_finite",
    "GreedyHittingSet": "polynomial_combinatorics_finite",
    "LinearProgramPackingDualityKit": "polynomial_combinatorics_finite",
    "PositiveSpectralExcessKit": "polynomial_combinatorics_finite",
    "WeightedCovarianceKit": "polynomial_combinatorics_finite",
    "determinant_residue_fibers": "polynomial_combinatorics_finite",
    # Category 6: Explicit Bounds, Certificates & Junk-Value Guards
    "BinaryChunkNatPackingKit": "explicit_bounds_certs_guards",
    "BitPlaneBookKit": "explicit_bounds_certs_guards",
    "JunkValueKit": "explicit_bounds_certs_guards",
    "PackedConv32Kit": "explicit_bounds_certs_guards",
    "audit_statements": "explicit_bounds_certs_guards",
    "desk_capacity": "explicit_bounds_certs_guards",
    "lucas_anchor_certificates": "explicit_bounds_certs_guards",
    "olean_budget": "explicit_bounds_certs_guards",
    "JUNK_VALUES": "explicit_bounds_certs_guards",
    "LUCAS_ANCHOR_CERTS_GUIDE": "explicit_bounds_certs_guards",
    "TASK_VERDICT_CHECKLIST": "explicit_bounds_certs_guards",
    # Category 8: Literature Digests & Attempt Notes Index
    "FAILED_ROUTE_LESSONS": "literature_dead_ends",
    "LITERATURE_LIBRARY_GUIDE": "literature_dead_ends",
    "PARITY_BARRIERS_AND_2026_ROUTES": "literature_dead_ends",
    "ReflectedParityLiterature": "literature_dead_ends",
    "check_literature": "literature_dead_ends",
    "import_route_ledger": "literature_dead_ends",
    "lit_dedup": "literature_dead_ends",
    "lit_fetch": "literature_dead_ends",
    "lit_index": "literature_dead_ends",
    "route_barriers": "literature_dead_ends",
}


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def normalize_stage_to_category(stage: str, *, kind: str = "", entry_id: str = "", path: str = "") -> str:
    """Deterministically normalize a raw `stage` + entry metadata into one of the 8 canonical categories."""
    if entry_id in ENTRY_CATEGORY_OVERRIDES:
        return ENTRY_CATEGORY_OVERRIDES[entry_id]

    if kind == "lean":
        if (
            entry_id.startswith(("Zeta", "Montgomery", "AnalyticDisk", "DiskTaylor"))
            or "PairCorrelation" in entry_id
            or "Contour" in entry_id
        ):
            return "zeta_zeros_contours"
        if entry_id.startswith(("DirichletL", "MajorArc", "TwistedPrimeSum")) or path.startswith("lean/TwistedPrimeSumGRH/"):
            return "major_arcs_dirichlet_l"
        if entry_id.endswith(("CircleKit", "DispersionKit")):
            return "minor_arcs_kuznetsov_expsums"

    stage_key = stage.strip().lower().replace(" ", "-")
    mapped = STAGE_NORMALIZATION_MAP.get(stage_key)
    if mapped is not None:
        return mapped

    if kind in ("cli", "document"):
        return "automation_clis_infra"
    return "explicit_bounds_certs_guards"


# ---------------------------------------------------------------------------
# 2. Public Symbol Scanner & Closure Weight Classification
# ---------------------------------------------------------------------------

_PUBLIC_DECL_RE = re.compile(
    r"(?m)^[ \t]*((?:@\[[^\]]*\]\s*|(?:protected|noncomputable|nonrec|scoped)\b\s*)*)"
    r"\b(theorem|lemma|def|abbrev|structure|class)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_PRIVATE_RE = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*private\b")


def extract_public_symbols(cleaned_source: str, limit: int = 5) -> list[str]:
    """Extract up to `limit` distinct public declaration short names from stripped Lean source."""
    private_lines = {m.start() for m in _PRIVATE_RE.finditer(cleaned_source)}
    seen: set[str] = set()
    symbols: list[str] = []
    for m in _PUBLIC_DECL_RE.finditer(cleaned_source):
        line_start = cleaned_source.rfind("\n", 0, m.start()) + 1
        if any(line_start <= p <= m.start() for p in private_lines):
            continue
        short = m.group(3).split(".")[-1]
        if short not in seen:
            seen.add(short)
            symbols.append(short)
            if len(symbols) >= limit:
                break
    return symbols


def classify_weight_tier(catalogued_closure_lines: int) -> str:
    """Classify compilation weight tier from total catalogued local toolkit closure line count."""
    if catalogued_closure_lines < 250:
        return "Light (<250L)"
    if catalogued_closure_lines <= 800:
        return "Medium (250-800L)"
    return "Heavy (>800L)"


# ---------------------------------------------------------------------------
# 3. Literature & Unverified Attempt-Note Loaders
# ---------------------------------------------------------------------------

TASK_ID_RE = re.compile(r"\bL-goldbach-[a-z0-9-]+\b")
MD_REL_LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*([^)\s]+?)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")
# Explicit structured frontmatter/metadata tag (if an attempt shard explicitly sets `verdict: ...`).
_EXPLICIT_VERDICT_FIELD_RE = re.compile(r"(?m)^[ \t]*verdict[ \t]*:[ \t]*([A-Za-z0-9_ /\-]+?)[ \t]*$")
# Explicit positive `statement_seems_false = true / 是 / yes` only (never matches `= 否` / `= false` / `= no`).
_EXPLICIT_POSITIVE_SEEMS_FALSE_RE = re.compile(
    r"\bstatement_seems_false\b[ \t]*[:=][ \t]*(?:true|yes|是|1)\b",
    re.I,
)


def load_literature_entries(root: Path) -> list[dict[str, Any]]:
    """Load literature entries from `docs/literature/index.d/*.json` plus legacy `index.json` if present."""
    by_id: dict[str, dict[str, Any]] = {}
    lit_dir = root / "docs" / "literature"

    legacy = lit_dir / "index.json"
    if legacy.is_file():
        try:
            payload = json.loads(legacy.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            payload = None
        items: list[Any] = []
        if isinstance(payload, list):
            items = payload
        elif isinstance(payload, dict) and isinstance(payload.get("entries"), list):
            items = payload["entries"]
        for obj in items:
            if isinstance(obj, dict) and isinstance(obj.get("id"), str) and obj["id"].strip():
                by_id[obj["id"].strip()] = dict(obj)

    index_d = lit_dir / "index.d"
    if index_d.is_dir():
        for sp in sorted(index_d.glob("*.json")):
            if not sp.is_file():
                continue
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
            if isinstance(obj, dict) and isinstance(obj.get("id"), str) and obj["id"].strip():
                rec = dict(obj)
                rec["_shard_path"] = sp.relative_to(root).as_posix()
                by_id[obj["id"].strip()] = rec

    return [by_id[k] for k in sorted(by_id)]


def _load_legacy_attempts_readme_rows(attempts_dir: Path) -> dict[Path, tuple[str, str, str]]:
    """Parse legacy `docs/attempts/README.md` table rows into `{resolved_doc_path: (date, topic, status)}`."""
    readme = attempts_dir / "README.md"
    if not readme.is_file():
        return {}
    rows: dict[Path, tuple[str, str, str]] = {}
    text = readme.read_text(encoding="utf-8", errors="replace")
    for raw_ln in text.splitlines():
        ln = raw_ln.strip()
        if not ln.startswith("|") or not ln.endswith("|"):
            continue
        cells = [c.strip() for c in ln.strip("|").split("|")]
        if len(cells) < 4:
            continue
        if all(set(c) <= {":", "-", " "} for c in cells if c):
            continue
        if cells[0] in ("日期", "Date", "date"):
            continue
        for m in MD_REL_LINK_RE.finditer(cells[3]):
            target = m.group(1).split("#", 1)[0].strip()
            if not target or target.lower().startswith(("http://", "https://", "mailto:")):
                continue
            cand = (readme.parent / target).resolve()
            if cand.is_file():
                rows[cand] = (cells[0], cells[1], cells[2])
    return rows


def load_attempt_notes(root: Path) -> list[dict[str, Any]]:
    """Discover and summarize attempt notes in `docs/attempts/` without guessing verdicts from naive keywords.

    Reuses `distill_knowledge.discover_attempt_documents(root)` and reports ONLY:
      - an explicit structured `verdict:` header field or explicit positive
        `statement_seems_false = true/是` metadata when present, OR
      - the verbatim contributor-written `状态` cell from `docs/attempts/index.d/*.md`
        or `docs/attempts/README.md`, OR
      - `"Unclassified attempt note (read write-up)"` when no table status is recorded.
    """
    root = root.resolve()
    attempts_dir = root / "docs" / "attempts"
    if not attempts_dir.is_dir():
        return []

    legacy_rows = _load_legacy_attempts_readme_rows(attempts_dir)
    records: list[dict[str, Any]] = []

    for doc, shard_path in DK.discover_attempt_documents(root):
        rel_path = doc.relative_to(root).as_posix()
        text = doc.read_text(encoding="utf-8", errors="replace")
        shard_rel = shard_path.relative_to(root).as_posix() if shard_path is not None else None
        shard_text = (
            shard_path.read_text(encoding="utf-8", errors="replace")
            if shard_path is not None and shard_path != doc
            else (text if doc.parent.name == "index.d" else "")
        )
        combined = f"{text}\n{shard_text}" if shard_text else text

        topic_cell, status_cell = DK._extract_shard_table_fields(shard_text)
        date_cell = ""
        if not status_cell and doc in legacy_rows:
            date_cell, legacy_topic, legacy_status = legacy_rows[doc]
            topic_cell = topic_cell or legacy_topic
            status_cell = status_cell or legacy_status

        # strip inline links from status_cell if a 3-column shard combined status + link
        clean_status = MD_REL_LINK_RE.sub("", status_cell).replace("**", "").strip(" 。.;；—-")

        m_verdict = _EXPLICIT_VERDICT_FIELD_RE.search(combined)
        if m_verdict:
            reported_status = m_verdict.group(1).strip()
            status_source = "explicit_verdict_field"
        elif _EXPLICIT_POSITIVE_SEEMS_FALSE_RE.search(combined):
            reported_status = clean_status or "statement_seems_false=true (contributor report)"
            status_source = "explicit_statement_seems_false_true"
        elif clean_status:
            reported_status = clean_status
            status_source = "shard_or_index_table"
        else:
            reported_status = "Unclassified attempt note (read write-up)"
            status_source = "unclassified"

        slug = doc.parent.name if doc.name.upper() == "README.MD" else doc.stem
        date_prefix = date_cell or (slug[:10] if re.match(r"^\d{4}-\d{2}-\d{2}", slug) else "")
        lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
        h1 = next((ln.lstrip("# ").strip() for ln in lines if ln.startswith("#")), topic_cell or slug)
        task_ids = sorted(set(TASK_ID_RE.findall(combined)))

        # Extract concise summary sentence from first conclusion bullet or shard topic/status
        takeaway = ""
        in_concl = False
        for ln in lines:
            if re.match(r"^#{1,3}\s*(?:0\.?\s*)?(?:核心结论|结论|一句话|Summary|Conclusion)", ln, re.I):
                in_concl = True
                continue
            if in_concl and ln.startswith("#"):
                break
            if in_concl and re.match(r"^(?:\d+\.|[-*])\s+", ln):
                cleaned = re.sub(r"^(?:\d+\.|[-*])\s+", "", ln).replace("**", "").strip()
                if len(cleaned) >= 12:
                    takeaway = cleaned[:200]
                    break
        if not takeaway:
            for ln in lines[1:10]:
                if not ln.startswith((">", "#", "|", "```")) and len(ln) >= 15:
                    takeaway = ln.replace("**", "")[:200]
                    break
        if not takeaway and topic_cell:
            takeaway = topic_cell.replace("**", "")[:200]
        if not takeaway:
            takeaway = h1.replace("**", "")[:200]

        records.append(
            {
                "slug": slug,
                "date": date_prefix,
                "path": rel_path,
                "index_shard": shard_rel,
                "title": h1,
                "task_ids": task_ids,
                "reported_status": reported_status,
                "status_source": status_source,
                "summary": takeaway,
            }
        )

    records.sort(key=lambda r: (str(r["path"]),))
    return records


# ---------------------------------------------------------------------------
# 4. Full Index Builder & Markdown Renderer
# ---------------------------------------------------------------------------

def format_target_link(root: Path, repo_rel_path: str, *, base_dir: Path | None) -> str:
    """Format a Markdown link target for `repo_rel_path`:
    - relative to `base_dir` when `base_dir` is inside `root` (passes `check_links.py`),
    - repo-relative POSIX path when rendered to stdout or outside `root`.
    """
    rel = PurePosixPath(repo_rel_path.replace("\\", "/"))
    if base_dir is None:
        return rel.as_posix()
    root_res = root.resolve()
    base_res = base_dir.resolve()
    try:
        base_res.relative_to(root_res)
    except ValueError:
        return rel.as_posix()
    target_abs = (root_res / rel.as_posix()).resolve()
    computed = Path(os.path.relpath(target_abs, base_res)).as_posix()
    if not computed.startswith((".", "/")):
        computed = f"./{computed}"
    return computed


def _escape_md_cell(text: str) -> str:
    return " ".join(text.splitlines()).replace("|", "\\|").strip()


def build_catalog_index_data(root: Path) -> dict[str, Any]:
    """Deterministically build the unified catalog index structure from `root`."""
    root = root.resolve()
    raw_entries = TC.load_merged_entries(root)

    # First pass: inspect catalogued Lean modules on disk using check_tool_catalog helpers
    lean_info_by_mod: dict[str, dict[str, Any]] = {}
    for entry in raw_entries:
        if entry.get("kind") != "lean":
            continue
        rel_path = str(entry["path"]).replace("\\", "/").strip()
        disk_path = root / rel_path
        mod_import = str(entry.get("import") or "").strip() or (CTC.module_name_from_path(rel_path) or "")

        raw_src = disk_path.read_text(encoding="utf-8", errors="replace") if disk_path.is_file() else ""
        cleaned = CTC.strip_lean_comments_and_strings(raw_src) if raw_src else ""
        line_count = len(raw_src.splitlines())
        direct_imports = CTC.parse_lean_imports(raw_src) if raw_src else [str(x) for x in (entry.get("imports") or [])]

        curated_syms = [str(s) for s in (entry.get("symbols") or []) if isinstance(s, str) and s.strip()]
        scanned_syms = extract_public_symbols(cleaned, limit=5) if cleaned else []
        merged_syms: list[str] = []
        for sym in [*curated_syms, *scanned_syms]:
            short = sym.split(".")[-1]
            if short and short not in merged_syms:
                merged_syms.append(sym if len(sym) <= 44 else short)
            if len(merged_syms) >= 5:
                break

        lean_info_by_mod[mod_import] = {
            "id": entry["id"],
            "path": rel_path,
            "import": mod_import,
            "line_count": line_count,
            "direct_imports": direct_imports,
            "symbols": merged_syms,
        }

    # Second pass: compute catalogued local kit closure, import depth, and import-prefix scope
    def _is_local_kit(imp: str) -> bool:
        return imp.startswith(("GoldbachCircleToolkit.", "TwistedPrimeSumGRH."))

    closure_cache: dict[str, set[str]] = {}
    depth_cache: dict[str, int] = {}

    def _compute_closure(mod: str, stack: frozenset[str] = frozenset()) -> set[str]:
        if mod in closure_cache:
            return closure_cache[mod]
        info = lean_info_by_mod.get(mod)
        if info is None:
            return set()
        acc: set[str] = set()
        for imp in info["direct_imports"]:
            if not _is_local_kit(imp) or imp == mod or imp in stack:
                continue
            if imp in lean_info_by_mod:
                acc.add(imp)
                acc |= _compute_closure(imp, stack | {mod})
        closure_cache[mod] = acc
        return acc

    def _compute_depth(mod: str, stack: frozenset[str] = frozenset()) -> int:
        if mod in depth_cache:
            return depth_cache[mod]
        info = lean_info_by_mod.get(mod)
        if info is None:
            return 0
        local_deps = [
            imp for imp in info["direct_imports"]
            if _is_local_kit(imp) and imp != mod and imp not in stack and imp in lean_info_by_mod
        ]
        d = 0 if not local_deps else 1 + max(_compute_depth(dep, stack | {mod}) for dep in local_deps)
        depth_cache[mod] = d
        return d

    for mod, info in lean_info_by_mod.items():
        trans = sorted(_compute_closure(mod))
        depth = _compute_depth(mod)
        catalogued_closure_lines = int(info["line_count"]) + sum(
            int(lean_info_by_mod[dep]["line_count"]) for dep in trans if dep in lean_info_by_mod
        )
        all_imps = list(info["direct_imports"]) + [
            imp
            for dep in trans
            if dep in lean_info_by_mod
            for imp in lean_info_by_mod[dep]["direct_imports"]
        ]
        is_grh = (
            mod.startswith("TwistedPrimeSumGRH.")
            or str(info["path"]).startswith("lean/TwistedPrimeSumGRH/")
            or any(imp.startswith(("TwistedPrimeSumGRH.", "Conjectures.", "Main", "New.", "ResearchSupport.")) for imp in all_imps)
        )
        scope_label = "GRH-Conditional (import-prefix)" if is_grh else "Pure-Mathlib (import-prefix)"
        info["transitive_local_kits"] = trans
        info["transitive_local_count"] = len(trans)
        info["import_depth"] = depth
        info["catalogued_closure_lines"] = catalogued_closure_lines
        info["import_scope"] = scope_label
        info["weight_tier"] = classify_weight_tier(catalogued_closure_lines)

    stage_counts: Counter[str] = Counter()
    stage_to_categories: dict[str, set[str]] = {}
    enriched_entries: list[dict[str, Any]] = []

    for entry in raw_entries:
        entry_id = str(entry["id"]).strip()
        kind = str(entry["kind"]).strip()
        raw_stage = str(entry["stage"]).strip()
        rel_path = str(entry["path"]).replace("\\", "/").strip()
        summary = str(entry["summary"]).strip()
        cat_slug = normalize_stage_to_category(raw_stage, kind=kind, entry_id=entry_id, path=rel_path)

        stage_counts[raw_stage] += 1
        stage_to_categories.setdefault(raw_stage, set()).add(cat_slug)

        item: dict[str, Any] = {
            "id": entry_id,
            "kind": kind,
            "raw_stage": raw_stage,
            "category": cat_slug,
            "path": rel_path,
            "exists_on_disk": (root / rel_path).exists(),
            "summary": summary,
        }
        if kind == "lean":
            mod_import = str(entry.get("import") or "").strip() or (CTC.module_name_from_path(rel_path) or "")
            l_info = lean_info_by_mod.get(mod_import, {})
            scope_val = l_info.get("import_scope", "Pure-Mathlib (import-prefix)")
            item.update(
                {
                    "import": mod_import,
                    "import_scope": scope_val,
                    "axiom_tier": scope_val,
                    "weight_tier": l_info.get("weight_tier", "Light (<250L)"),
                    "line_count": l_info.get("line_count", 0),
                    "catalogued_closure_lines": l_info.get("catalogued_closure_lines", 0),
                    "transitive_local_kits": l_info.get("transitive_local_kits", []),
                    "transitive_local_count": l_info.get("transitive_local_count", 0),
                    "import_depth": l_info.get("import_depth", 0),
                    "symbols": l_info.get("symbols", []),
                }
            )
        elif kind in ("cli", "experiment"):
            item["argv"] = [str(tok) for tok in (entry.get("argv") or [])]

        enriched_entries.append(item)

    kind_order = {"lean": 0, "cli": 1, "experiment": 2, "document": 3}
    enriched_entries.sort(
        key=lambda e: (CATEGORY_INDEX[e["category"]], kind_order.get(e["kind"], 9), e["id"].casefold(), e["id"])
    )

    literature_rows = load_literature_entries(root)
    attempt_notes = load_attempt_notes(root)

    categories_payload: list[dict[str, Any]] = []
    for slug, title_en, title_zh in CANONICAL_CATEGORIES:
        cat_items = [e for e in enriched_entries if e["category"] == slug]
        categories_payload.append(
            {
                "slug": slug,
                "index": CATEGORY_META[slug][0],
                "title_en": title_en,
                "title_zh": title_zh,
                "lean_count": sum(1 for e in cat_items if e["kind"] == "lean"),
                "cli_count": sum(1 for e in cat_items if e["kind"] == "cli"),
                "experiment_count": sum(1 for e in cat_items if e["kind"] == "experiment"),
                "document_count": sum(1 for e in cat_items if e["kind"] == "document"),
                "entries": cat_items,
            }
        )

    lean_entries = [e for e in enriched_entries if e["kind"] == "lean"]
    return {
        "schema": "goldbach_catalog_index.v2",
        "counts": {
            "total_catalog_entries": len(enriched_entries),
            "lean_modules": len(lean_entries),
            "pure_mathlib_prefix_modules": sum(
                1 for e in lean_entries if e.get("import_scope") == "Pure-Mathlib (import-prefix)"
            ),
            "grh_conditional_prefix_modules": sum(
                1 for e in lean_entries if e.get("import_scope") == "GRH-Conditional (import-prefix)"
            ),
            "cli_tools": sum(1 for e in enriched_entries if e["kind"] == "cli"),
            "experiments": sum(1 for e in enriched_entries if e["kind"] == "experiment"),
            "documents": sum(1 for e in enriched_entries if e["kind"] == "document"),
            "literature_digests": len(literature_rows),
            "attempt_notes": len(attempt_notes),
            "raw_stage_variants": len(stage_counts),
            "canonical_categories": len(CANONICAL_CATEGORIES),
        },
        "stage_normalization": [
            {
                "raw_stage": st,
                "count": stage_counts[st],
                "default_category": STAGE_NORMALIZATION_MAP.get(st.lower(), "automation_clis_infra"),
                "routed_categories": sorted(stage_to_categories[st], key=lambda s: CATEGORY_INDEX[s]),
            }
            for st in sorted(stage_counts)
        ],
        "attempt_notes": attempt_notes,
        "categories": categories_payload,
        "literature": literature_rows,
    }


def _link_if_exists(root: Path, label: str, repo_rel_path: str, *, base_dir: Path | None) -> str:
    if base_dir is not None and (root / repo_rel_path).exists():
        return f"[{label}]({format_target_link(root, repo_rel_path, base_dir=base_dir)})"
    return label


def render_catalog_index_markdown(
    data: dict[str, Any],
    root: Path,
    *,
    base_dir: Path | None = None,
) -> str:
    """Render the unified battlespace Markdown index.

    When `base_dir` is inside `root` (e.g. `root / "docs"` when `--out docs/CATALOG_INDEX.md`),
    every link is rendered relative to `base_dir` and verified to exist on disk.
    When rendered to `stdout` (`base_dir=None`), paths are shown as clean repo-relative POSIX paths.
    """
    root = root.resolve()
    lines: list[str] = [
        "# Unified Battlespace Catalog & Attempt-Notes Index",
        "",
        f"> **On-Demand Agent Navigation View** — generated deterministically by {_link_if_exists(root, '`scripts/build_catalog_index.py`', 'scripts/build_catalog_index.py', base_dir=base_dir)} (zero LLM calls; run locally to `stdout` or `--out <path>`, do **not** commit generated monolith copies to Git).",
        f"> **Methodological Scope**: **Import Scope** (`Pure-Mathlib (import-prefix)` vs `GRH-Conditional (import-prefix)`) is inferred statically from Lean `import` prefixes (not a kernel `#print axioms` check; run `verify.py` for kernel axiom audits). **Weight Tier** (`Light (<250L)` / `Medium (250-800L)` / `Heavy (>800L)`) sums line counts across **catalogued local** `GoldbachCircleToolkit.*` / `TwistedPrimeSumGRH.*` dependencies.",
        f"> **Pre-Flight Checks**: Audit statements with `python3 scripts/audit_statements.py --fail-on high file <target.lean>` ({_link_if_exists(root, '`docs/guides/JUNK_VALUES.md`', 'docs/guides/JUNK_VALUES.md', base_dir=base_dir)}) and check `.olean` budgets with {_link_if_exists(root, '`scripts/olean_budget.py`', 'scripts/olean_budget.py', base_dir=base_dir)} (see {_link_if_exists(root, '`skills/goldbach-toolkit/SKILL.md`', 'skills/goldbach-toolkit/SKILL.md', base_dir=base_dir)}).",
        "",
        "## Battlespace Category Directory",
        "",
        "| # | Canonical Battlespace Category | 中文域界 |",
        "| :---: | :--- | :--- |",
    ]

    for cat in data["categories"]:
        idx = cat["index"]
        anchor = f"#cat-{idx}"
        lines.append(f"| `{idx}` | [{cat['title_en']}]({anchor}) | {cat['title_zh']} |")

    # Attempt & Route Notes Index (Unverified contributor summaries — never mislabelled as audited verdicts)
    lines += [
        "",
        "---",
        "",
        "## Attempt & Route Notes Index (Unverified Contributor Notes — Read Write-Ups Before Ruling Out Any Route)",
        "",
        f"> **Important**: Rows below index contributor notes from {_link_if_exists(root, '`docs/attempts/`', 'docs/attempts/README.md', base_dir=base_dir)} and {_link_if_exists(root, '`docs/attempts/index.d/`', 'docs/attempts/index.d/README.md', base_dir=base_dir)} using their self-reported status cells or explicit metadata (unverified contributor summaries, not kernel-checked verdicts). Always read the linked write-up and check exact hypotheses/constants before ruling out a route.",
        "",
        "| Reported Status (Unverified) | Task ID / Topic | Summary Excerpt | Writeup & Shard |",
        "| :--- | :--- | :--- | :--- |",
    ]

    for att in data["attempt_notes"]:
        task_label = ", ".join(f"`{tid}`" for tid in att["task_ids"][:2])
        if not task_label:
            task_label = _escape_md_cell(att["title"])[:64]
        status_cell = _escape_md_cell(att["reported_status"])
        summary_cell = _escape_md_cell(att["summary"])
        doc_name = (
            PurePosixPath(att["path"]).parent.name
            if PurePosixPath(att["path"]).name.upper() == "README.MD"
            else PurePosixPath(att["path"]).name
        )
        if base_dir is not None and (root / att["path"]).exists():
            doc_link = format_target_link(root, att["path"], base_dir=base_dir)
            link_cell = f"[`{doc_name}`]({doc_link})"
        else:
            link_cell = f"`{att['path']}`"
        if att.get("index_shard") and att["index_shard"] != att["path"]:
            if base_dir is not None and (root / att["index_shard"]).exists():
                shard_link = format_target_link(root, att["index_shard"], base_dir=base_dir)
                link_cell += f" · [`card`]({shard_link})"
            else:
                link_cell += f" · `{att['index_shard']}`"
        lines.append(f"| {status_cell} | {task_label} | {summary_cell} | {link_cell} |")

    # Stage Normalization Reference Table
    lines += [
        "",
        "<details>",
        "<summary><strong>Stage String Normalization Table (raw catalog <code>stage</code> → 8 Canonical Categories)</strong></summary>",
        "",
        "| Raw `stage` | Default Canonical Category | Routed Categories (with Domain Refinement) |",
        "| :--- | :--- | :--- |",
    ]
    for row in data["stage_normalization"]:
        def_idx, def_en, _ = CATEGORY_META[row["default_category"]]
        routed_str = ", ".join(f"`#{CATEGORY_META[s][0]} {CATEGORY_META[s][1].split(',')[0]}`" for s in row["routed_categories"])
        lines.append(f"| `{row['raw_stage']}` | `#{def_idx}` {def_en} | {routed_str} |")
    lines += ["", "</details>", ""]

    # Render each of the 8 Canonical Battlespace Categories
    for cat in data["categories"]:
        idx = cat["index"]
        slug = cat["slug"]
        lines += [
            "---",
            "",
            f"<a id=\"cat-{idx}\"></a>",
            "",
            f"## {idx}. {cat['title_en']} (`{cat['title_zh']}`)",
            "",
        ]

        lean_items = [e for e in cat["entries"] if e["kind"] == "lean"]
        other_items = [e for e in cat["entries"] if e["kind"] != "lean"]

        if lean_items:
            lines += [
                "### Catalogued Lean Modules",
                "",
                "| Module & Source | `import` Path | Import Scope (by prefix) | Weight Tier (Catalogued Local Closure) | Key Exported Symbols | Summary |",
                "| :--- | :--- | :---: | :--- | :--- | :--- |",
            ]
            for m in lean_items:
                if base_dir is not None and m["exists_on_disk"]:
                    link_cell = f"[`{m['id']}`]({format_target_link(root, m['path'], base_dir=base_dir)})"
                else:
                    link_cell = f"`{m['id']}` (`{m['path']}`)"
                own_l = m["line_count"]
                clos_l = m["catalogued_closure_lines"]
                dep_cnt = m["transitive_local_count"]
                depth = m["import_depth"]
                if dep_cnt == 0:
                    weight_cell = f"`{m['weight_tier']}` · {own_l}L · 0 local kits"
                else:
                    weight_cell = (
                        f"`{m['weight_tier']}` · {own_l}L ({clos_l}L catalogued closure, "
                        f"{dep_cnt} local kit{'s' if dep_cnt != 1 else ''}, d={depth})"
                    )
                syms = ", ".join(f"`{_escape_md_cell(s)}`" for s in m["symbols"][:4]) or "—"
                summary_cell = _escape_md_cell(m["summary"])
                lines.append(
                    f"| {link_cell} | `import {m['import']}` | `{m['import_scope']}` | {weight_cell} | {syms} | {summary_cell} |"
                )
            lines.append("")

        if other_items:
            lines += [
                "### CLIs, Experiments & Reference Guides",
                "",
                "| ID & File | Kind | Raw Stage | Invocation / Summary |",
                "| :--- | :---: | :---: | :--- |",
            ]
            for e in other_items:
                if base_dir is not None and e["exists_on_disk"]:
                    link_cell = f"[`{e['id']}`]({format_target_link(root, e['path'], base_dir=base_dir)})"
                else:
                    link_cell = f"`{e['id']}` (`{e['path']}`)"
                summary_cell = _escape_md_cell(e["summary"])
                if e.get("argv"):
                    argv_str = " ".join(e["argv"])
                    summary_cell = f"`{_escape_md_cell(argv_str)}` — {summary_cell}"
                lines.append(f"| {link_cell} | `{e['kind']}` | `{e['raw_stage']}` | {summary_cell} |")
            lines.append("")

        if slug == "literature_dead_ends" and data["literature"]:
            lines += [
                "### Literature & Frontier Digests (`docs/literature/index.d/`)",
                "",
                "> Query programmatically with `python3 scripts/lit_index.py --query <term>` or `--barrier <B-id>` / `--module <KitName>`.",
                "",
                "| Entry ID & Digest | Year & Authors | Audit Status & Hypotheses | Linked Kits / Barriers | One-Line Takeaway & Applicability Caveat |",
                "| :--- | :--- | :---: | :--- | :--- |",
            ]
            for lit in data["literature"]:
                lit_id = str(lit.get("id", "")).strip()
                digest_rel = str(lit.get("digest_path") or "").replace("\\", "/").strip()
                shard_rel = str(lit.get("_shard_path") or f"docs/literature/index.d/{lit_id}.json").replace("\\", "/")
                chosen_rel = digest_rel if (digest_rel and (root / digest_rel).is_file()) else (
                    shard_rel if (root / shard_rel).is_file() else ""
                )
                if base_dir is not None and chosen_rel:
                    id_cell = f"[`{lit_id}`]({format_target_link(root, chosen_rel, base_dir=base_dir)})"
                elif chosen_rel:
                    id_cell = f"`{lit_id}` (`{chosen_rel}`)"
                else:
                    id_cell = f"`{lit_id}`"

                year = str(lit.get("year") or "—")
                authors_raw = lit.get("authors") or []
                if isinstance(authors_raw, list) and authors_raw:
                    authors_short = ", ".join(str(a).split(",")[0] for a in authors_raw[:2])
                    if len(authors_raw) > 2:
                        authors_short += " et al."
                else:
                    authors_short = "—"
                author_cell = _escape_md_cell(f"{year} · {authors_short}")

                audit_obj = lit.get("audit") if isinstance(lit.get("audit"), dict) else {}
                tax_obj = lit.get("taxonomy") if isinstance(lit.get("taxonomy"), dict) else {}
                audit_status = str(audit_obj.get("status") or "UNAUDITED")
                hyps = ",".join(str(h) for h in (tax_obj.get("hypotheses") or [])[:2]) or "—"
                audit_cell = f"`{audit_status}` (`{_escape_md_cell(hyps)}`)"

                rel_mods = [str(m) for m in (tax_obj.get("related_toolkit_modules") or [])[:2]]
                rel_bars = [str(b).split("-")[0] for b in (tax_obj.get("related_barriers") or [])[:2]]
                links_tokens = [f"`{_escape_md_cell(tok)}`" for tok in [*rel_mods, *rel_bars] if tok]
                links_cell = ", ".join(links_tokens) or "—"

                takeaway = _escape_md_cell(str(lit.get("one_line_takeaway") or lit.get("title") or ""))[:220]
                lines.append(f"| {id_cell} | {author_cell} | {audit_cell} | {links_cell} | {takeaway} |")
            lines.append("")

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# 5. CLI Entrypoint
# ---------------------------------------------------------------------------

def _resolve_out_path(root: Path, out_arg: Path | None) -> Path | None:
    if out_arg is None:
        return None
    if out_arg.is_absolute():
        return out_arg
    cwd_cand = Path.cwd() / out_arg
    root_cand = root / out_arg
    if root != REPO_ROOT.resolve() and (root_cand.parent.exists() or out_arg == DEFAULT_CHECK_OUT_REL):
        return root_cand
    return cwd_cand


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Build an on-demand unified battlespace catalog & attempt-notes index "
            "(prints Markdown to stdout by default, or writes to --out PATH)."
        )
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory (default: repository root containing scripts/)",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional Markdown file path to write or check (default: print to stdout without writing files)",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that the file at --out (required with --check) exists with LF endings and matches output",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="emit_json",
        help="Emit the structured catalog index JSON payload to stdout",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.check and args.out is None:
        parser.error("--check requires --out PATH")
    root = args.root.resolve()
    if not root.is_dir():
        print(f"ERROR: repository root does not exist: {root}", file=sys.stderr)
        return 2

    out_path = _resolve_out_path(root, args.out)
    base_dir = out_path.resolve().parent if out_path is not None else None
    data = build_catalog_index_data(root)
    expected_md = render_catalog_index_markdown(data, root, base_dir=base_dir)
    expected_bytes = expected_md.encode("utf-8")

    if args.check:
        assert out_path is not None
        if not out_path.is_file():
            print(
                f"FAIL: catalog index missing at {out_path}. "
                f"Generate locally with `python scripts/build_catalog_index.py --out {out_path}`.",
                file=sys.stderr,
            )
            return 1
        actual_bytes = out_path.read_bytes()
        if b"\r" in actual_bytes:
            print(
                f"FAIL: {out_path} contains CRLF line endings; expected strict LF.",
                file=sys.stderr,
            )
            return 1
        if actual_bytes != expected_bytes:
            print(
                f"FAIL: {out_path} is out of date with repository state. "
                f"Regenerate with `python scripts/build_catalog_index.py --out {out_path}`.",
                file=sys.stderr,
            )
            return 1
        if args.emit_json:
            print(json.dumps(data, indent=2, ensure_ascii=False))
        else:
            c = data["counts"]
            print(
                f"PASS: {out_path.name} is byte-for-byte up-to-date "
                f"(lean={c['lean_modules']}, cli={c['cli_tools']}, exp={c['experiments']}, "
                f"doc={c['documents']}, lit={c['literature_digests']}, attempts={c['attempt_notes']})."
            )
        return 0

    if args.emit_json:
        if out_path is not None:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(expected_md, encoding="utf-8", newline="\n")
        print(json.dumps(data, indent=2, ensure_ascii=False))
        return 0

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(expected_md, encoding="utf-8", newline="\n")
        c = data["counts"]
        print(
            f"Wrote {out_path} "
            f"(categories={c['canonical_categories']}, lean={c['lean_modules']}, "
            f"cli={c['cli_tools']}, exp={c['experiments']}, doc={c['documents']}, "
            f"lit={c['literature_digests']}, attempts={c['attempt_notes']})."
        )
        return 0

    sys.stdout.write(expected_md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
