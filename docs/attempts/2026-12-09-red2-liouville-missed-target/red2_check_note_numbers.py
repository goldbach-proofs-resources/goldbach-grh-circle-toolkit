#!/usr/bin/env python3
"""Compare selected research-note tables against the numerical scripts.

The notes quote a table of ratios, a per-layer breakdown, the singular-series fit and a
few concrete even integers.  Each of those numbers was produced by one of the scripts in
this directory; this script runs those scripts and compares their output with the notes,
so that a later change to a script cannot silently leave the notes quoting stale figures.

The comparison is against the tools themselves rather than a re-implementation: an
earlier version of this script recomputed the model itself and disagreed with the tools,
which shows how easily the model can drift.

Usage:
    python red2_check_note_numbers.py [--max-n 10000000] [--notes-dir .]
"""
from __future__ import annotations

import argparse
import math
import pathlib
import re
import subprocess
import sys

RATIO_TABLE = {100: 1.309, 1000: 1.198, 5000: 0.967, 20000: 0.905,
               100000: 0.824, 200000: 0.790, 1000000: 0.723, 10000000: 0.648}
LAYER_TABLE = {
    1000: {1: 1.198, 3: 0.092},
    5000: {1: 0.967, 3: 0.049, 7: 0.013},
    20000: {1: 0.905, 3: 0.029, 7: 0.012, 9: 0.014},
}
SIGMA_FITS = {20000: (0.483, 1.949), 100000: (0.455, 2.156),
              1000000: (0.409, 2.437), 10000000: (0.366, 2.719)}
SPREAD_RANGE = {20000: (0.652, 2.079), 100000: (0.586, 2.003)}


def run(script: pathlib.Path, args) -> str:
    out = subprocess.run([sys.executable, str(script)] + [str(a) for a in args],
                         capture_output=True, text=True, encoding="utf-8", errors="replace")
    if out.returncode != 0:
        raise SystemExit("script failed: " + script.name + "\n" + (out.stderr or out.stdout)[:800])
    return out.stdout


def parse_layer_table(text: str) -> dict:
    """returns {N: {d: ratio}} from the per-layer output of the layer tool"""
    result = {}
    N = None
    for line in text.splitlines():
        m = re.match(r"^\s*(\d+)\s+(\d+)\s+([\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+"
                     r"([-\d.]+)\s+([-\d.]+)", line)
        if m:
            N = int(m.group(1))
            result.setdefault(N, {})
            continue
        m = re.match(r"^\s*d =\s*(\d+): worst\s+([\d.]+)\s+worst/budget\s+([-\d.]+)", line)
        if m and N is not None:
            result[N][int(m.group(1))] = float(m.group(3))
    return result


def parse_spread(text: str) -> dict:
    """returns {N: (slope, threshold, minimum, maximum)}"""
    result = {}
    N = None
    for line in text.splitlines():
        m = re.match(r"^N in \[(\d+), (\d+)\]", line)
        if m:
            N = (int(m.group(1)) + int(m.group(2))) // 2
            continue
        m = re.search(r"fit ratio = ([-\d.]+) \+ ([-\d.]+) \* sigma", line)
        if m and N is not None:
            slope = float(m.group(2))
            result.setdefault(N, {})["slope"] = slope
            result[N]["threshold"] = (1.0 - float(m.group(1))) / slope if slope else float("nan")
            continue
        m = re.search(r"ratio to budget: min ([-\d.]+).*max ([-\d.]+)", line)
        if m and N is not None:
            result.setdefault(N, {})["min"] = float(m.group(1))
            result.setdefault(N, {})["max"] = float(m.group(2))
    return result


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--notes-dir", default=None,
                    help="repository root containing docs/attempts (default: infer from script path)")
    ap.add_argument("--max-n", type=int, default=10000000)
    args = ap.parse_args()

    here = (pathlib.Path(args.notes_dir) if args.notes_dir
            else pathlib.Path(__file__).resolve().parents[3]).resolve()
    notes = list(here.glob("docs/attempts/2026-12-09-red2-*.md"))
    if not notes:
        print("no notes found under " + str(here))
        return 2

    problems = []
    checked = 0

    targets = sorted(N for N in RATIO_TABLE.keys() | LAYER_TABLE.keys() if N <= args.max_n)
    if not targets:
        ap.error("--max-n must include at least one reference size")
    print("running the layer tool on %d sizes" % len(targets))
    layer_text = run(here / "docs/attempts/2026-12-09-red2-liouville-missed-target" / "red2_check_all_layers_at_miss.py",
                     ["--max-n", args.max_n, "--targets"] + targets + ["--per-layer"])
    layers = parse_layer_table(layer_text)
    for N, quoted in sorted(RATIO_TABLE.items()):
        if N > args.max_n:
            continue
        got = layers.get(N, {}).get(1)
        checked += 1
        if got is None or abs(got - quoted) > 0.01:
            problems.append("worst ratio at N = %d: notes quote %.3f, tool gives %s"
                            % (N, quoted, got))
    for N, per_layer in sorted(LAYER_TABLE.items()):
        if N > args.max_n:
            continue
        for d, quoted in sorted(per_layer.items()):
            got = layers.get(N, {}).get(d)
            checked += 1
            if got is None or abs(got - quoted) > 0.005:
                problems.append("layer d = %d at N = %d: notes quote %.3f, tool gives %s"
                                % (d, N, quoted, got))

    spreads = sorted(N for N in SIGMA_FITS.keys() | SPREAD_RANGE.keys() if N <= args.max_n)
    if spreads:
        print("running the singular series script on %d sizes" % len(spreads))
        spread_text = run(here / "docs/attempts/2026-12-09-red2-liouville-missed-target" / "red2_typical_spread.py",
                          ["--sizes"] + spreads + ["--half-width", 200])
        got = parse_spread(spread_text)
        for N, (quoted_slope, quoted_star) in sorted(SIGMA_FITS.items()):
            if N > args.max_n:
                continue
            if not all(math.isfinite(got.get(N, {}).get(k, math.nan)) for k in ("slope", "threshold")):
                problems.append("missing or nonfinite slope/threshold at N = %d" % N)
                continue
            checked += 1
            if abs(got[N]["slope"] - quoted_slope) > 0.02:
                problems.append("sigma slope at N = %d: notes quote %.3f, script gives %.3f"
                                % (N, quoted_slope, got[N]["slope"]))
            if abs(got[N]["threshold"] - quoted_star) > 0.05:
                problems.append("threshold at N = %d: notes quote %.3f, script gives %.3f"
                                % (N, quoted_star, got[N]["threshold"]))
        for N, (quoted_lo, quoted_hi) in sorted(SPREAD_RANGE.items()):
            if N > args.max_n:
                continue
            if not all(math.isfinite(got.get(N, {}).get(k, math.nan)) for k in ("min", "max")):
                problems.append("missing or nonfinite min/max at N = %d" % N)
                continue
            checked += 1
            if abs(got[N]["min"] - quoted_lo) > 0.02:
                problems.append("spread minimum at N = %d: notes quote %.3f, script gives %.3f"
                                % (N, quoted_lo, got[N]["min"]))
            if abs(got[N]["max"] - quoted_hi) > 0.02:
                problems.append("spread maximum at N = %d: notes quote %.3f, script gives %.3f"
                                % (N, quoted_hi, got[N]["max"]))

    text = "".join(path.read_text(encoding="utf-8") for path in notes)
    for label, value in [("ratio table", RATIO_TABLE[1000]),
                          ("layer d=3 at 20000", LAYER_TABLE[20000][3]),
                          ("sigma slope", SIGMA_FITS[20000][0]),
                          ("threshold", SIGMA_FITS[20000][1]),
                          ("spread max", SPREAD_RANGE[20000][1])]:
        checked += 1
        if ("%.3f" % value) not in text:
            problems.append("the notes do not mention the quoted value %s = %.3f"
                            % (label, value))

    print("compared %d quoted quantities" % checked)
    if problems:
        print("== mismatch ==")
        for p in problems:
            print("  " + p)
        return 1
    print("selected comparisons passed up to N = %d" % args.max_n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
