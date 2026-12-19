"""Query the repository's offline agent tool catalog (monolith + docs/catalog.d/*.json). Output is a JSON array."""
from __future__ import annotations

import argparse
import io
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
REQUIRED_SHARD_STR_FIELDS = ("id", "kind", "stage", "summary", "path")

# The allowed `stage` values. Lean kits and mathematical documents use a topic; CLIs and
# workflow documents use the step of an agent's work they serve. `tests/test_catalog_stages.py`
# rejects any other value, and `build_catalog_index.py` maps each one to its index category.
STAGES: dict[str, str] = {
    # topics
    "major-arcs": "major arcs, Dirichlet characters and L-functions, explicit formulas",
    "zeta": "zeta zeros, pair correlation, contour integrals",
    "harmonic": "minor arcs, exponential sums, Fourier and harmonic analysis",
    "sieve-linnik": "sieves, Buchstab switching, prime counting, Linnik-type arguments",
    "residue": "residue classes, congruences, fibres",
    "polynomial": "polynomial energy, moments, polynomial identities",
    "combinatorics": "finite and additive combinatorics, graphs, coverings",
    "algebra": "elementary and multiplicative number theory: divisor sums, factorisation, perfect numbers",
    "explicit-bounds": "explicit numerical bounds and certificates",
    # steps of the work
    "orient": "entry points and overviews: read first",
    "discover": "search and triage: lemmas, tasks, literature, related results",
    "prove": "generators of proof text",
    "assemble": "packaging a delivery: inlining, minifying, pruning",
    "verify": "checks and audits before submitting or merging",
    "iterate": "conventions and collaboration for the repair loop",
    # documents
    "literature": "literature digests and surveys",
    "research-audit": "audits of results in other repositories",
}

# Spellings that were in use, and the allowed value each one became.
STAGE_ALIASES: dict[str, str] = {
    "major-arc": "major-arcs",
    "minor-arc": "harmonic",
    "sieve": "sieve-linnik",
    "polynomial-energy": "polynomial",
    "research-survey": "literature",
    "cross-conjecture-audit": "research-audit",
}


def canonical_stage(stage: str) -> str:
    """The allowed value for `stage`, resolving a retired alias; unknown values are returned as is."""
    key = stage.strip().lower().replace(" ", "-")
    return STAGE_ALIASES.get(key, key)


def load_valid_shard(shard_path: Path) -> dict | None:
    """Parse and minimally validate one docs/catalog.d/*.json shard.

    Returns None (and logs a warning to stderr) if the shard is unreadable,
    invalid JSON, or missing required top-level string fields, so a single
    malformed shard cannot crash catalog consumers before CI runs check_tool_catalog.py.
    """
    try:
        obj = json.loads(shard_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"warning: skipping unreadable catalog shard {shard_path}: {exc}", file=sys.stderr)
        return None
    if not isinstance(obj, dict) or "entries" in obj:
        print(
            f"warning: skipping malformed catalog shard {shard_path}: expected a single entry object",
            file=sys.stderr,
        )
        return None
    missing = [k for k in REQUIRED_SHARD_STR_FIELDS if not isinstance(obj.get(k), str) or not obj.get(k)]
    if missing:
        print(
            f"warning: skipping malformed catalog shard {shard_path}: missing {', '.join(missing)}",
            file=sys.stderr,
        )
        return None
    return obj


def load_merged_entries(root: Path = REPO_ROOT) -> list[dict]:
    """Load catalog entries from docs/tool_catalog.json plus sorted docs/catalog.d/*.json shards."""
    entries: list[dict] = []
    monolith = root / "docs" / "tool_catalog.json"
    if monolith.is_file():
        data = json.loads(monolith.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or not isinstance(data.get("entries"), list):
            raise ValueError(f"{monolith}: expected an object with an entries list")
        for index, row in enumerate(data["entries"]):
            if not isinstance(row, dict) or any(
                not isinstance(row.get(key), str) or not row[key] for key in REQUIRED_SHARD_STR_FIELDS
            ):
                raise ValueError(f"{monolith}: malformed catalog entry at index {index}")
        entries.extend(data["entries"])
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for shard_path in sorted(shard_dir.glob("*.json")):
            if shard_path.is_file():
                parsed = load_valid_shard(shard_path)
                if parsed is not None:
                    entries.append(parsed)
    return entries


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> None:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root (default: this repository)")
    for field in ("kind", "stage"):
        parser.add_argument("--" + field, help=f"exact catalog {field}")
    parser.add_argument("--id", help="exact, case-sensitive catalog id")
    parser.add_argument("--family", help="exact, case-sensitive optional catalog family")
    parser.add_argument("--layer", help="exact, case-sensitive optional catalog layer")
    parser.add_argument("--query", default="", help="case-insensitive substring across record fields")
    args = parser.parse_args(argv)
    try:
        entries = load_merged_entries(args.root.resolve())
    except (OSError, ValueError) as exc:
        parser.error(f"cannot load tool catalog: {exc}")
    if args.stage is not None:
        args.stage = canonical_stage(args.stage)
    for field in ("kind", "stage"):
        value = getattr(args, field)
        choices = sorted({row[field] for row in entries})
        if value is not None and value not in choices:
            parser.error(f"argument --{field}: invalid choice: {value!r} (choose from {', '.join(choices)})")
    filters = {"kind": args.kind, "stage": args.stage, "id": args.id, "family": args.family, "layer": args.layer}
    matches = [
        row for row in entries
        if all(value is None or row.get(field) == value for field, value in filters.items())
        and args.query.casefold() in json.dumps(row, ensure_ascii=False).casefold()
    ]
    print(json.dumps(matches, indent=2))


if __name__ == "__main__":
    main()
