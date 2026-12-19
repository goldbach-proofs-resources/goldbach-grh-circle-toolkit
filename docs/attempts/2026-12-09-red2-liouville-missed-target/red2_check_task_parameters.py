#!/usr/bin/env python3
"""Check the scan scripts against the frozen statement of the task.

The numerical study of the route hard-codes the parameters of the blue tests: the budget
E_N = pi(N) / log log(N + 16), the bound q, d <= log(N + 2) on the modulus and the square
layer, the damping range 0 <= t <= 1, the shape of the permitted sample and the constant
weight.  A transcription slip in any of those would silently invalidate every figure in
the research note, so this script takes the frozen statement from the desk itself
(`goldbach_cli.py prepare`) and checks the parameters against it, then compares the
budget the scripts actually use with the budget recomputed from the statement.

Usage:
    python red2_check_task_parameters.py [--gap L-goldbach-liouville-red2-missed-target]
                                    [--cli <path to goldbach_cli.py>] [--work <repo>]
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import os
import pathlib
import re
import subprocess
import sys


def fetch_statement(cli: pathlib.Path, work: pathlib.Path, gap: str) -> tuple[str, dict]:
    if not cli.exists():
        raise SystemExit(
            "the desk CLI was not found at " + str(cli) + "\n"
            "pass --cli <path to goldbach_cli.py> and --work <repository directory>")
    out = subprocess.run(
        [sys.executable, str(cli), "prepare", gap],
        cwd=str(work), capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if out.returncode != 0:
        raise SystemExit("prepare failed: " + (out.stderr or out.stdout)[:400])
    data = json.loads(out.stdout)
    return data["gap"]["statement"], data["gap"]


def sieve(limit: int):
    spf = [0] * (limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            j = i * p
            if j > limit:
                break
            spf[j] = p
    return primes


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--gap", default="L-goldbach-liouville-red2-missed-target")
    ap.add_argument("--cli", default="goldbach_cli.py",
                    help="path to the desk CLI (goldbach_cli.py) used to read the frozen statement")
    ap.add_argument("--work", default=".",
                    help="working directory for the CLI call")
    ap.add_argument("--scan", default=None, help="path to red2_check_all_layers_at_miss.py")
    args = ap.parse_args()

    cli = pathlib.Path(args.cli).resolve()
    work = pathlib.Path(args.work).resolve()
    statement, meta = fetch_statement(cli, work, args.gap)
    print("task:", meta["id"], "| file:", meta.get("file"))

    problems = []
    notes = []

    m_budget = re.search(r"Real\.log \(Real\.log \(\(X : .\) \+ (\d+)\)\)", statement)
    if not m_budget:
        problems.append("budget denominator not found in the frozen statement")
    else:
        shift = int(m_budget.group(1))
        notes.append("budget shift (N + %d) taken from the statement" % shift)
        if shift != 16:
            problems.append("budget shift is %d, the scan scripts use 16" % shift)

    m_layer = re.search(r"\(q : .\) ≤ Real\.log \(\(X : .\) \+ (\d+)\)", statement)
    m_layer_d = re.search(r"\(d : .\) ≤ Real\.log \(\(X : .\) \+ (\d+)\)", statement)
    if not m_layer or not m_layer_d:
        problems.append("layer/modulus bound not found in the frozen statement")
    else:
        shift = int(m_layer.group(1))
        shift_d = int(m_layer_d.group(1))
        notes.append("layer and modulus bound log(N + %d) taken from the statement" % shift)
        if shift != 2 or shift_d != 2:
            problems.append("layer/modulus shift is %d/%d, the scan scripts use 2" % (shift, shift_d))

    for label, pattern in [
        ("damping range 0 <= t <= 1", r"0 ≤ t → t ≤ 1"),
        ("interval sample Finset.Ioc l u", r"Finset\.Ioc l u"),
        ("residue condition n % q = r", r"n % q = r"),
        ("square layer condition d^2 | value n", r"d\^2 ∣ value n"),
        ("prime condition", r"n\.Prime"),
        ("constant weight fun _ => 1", r"fun _ => 1"),
        ("budget numerator pi(N)", r"\(Finset\.range X\)\.filter Nat\.Prime"),
    ]:
        if re.search(pattern, statement):
            notes.append("found: " + label)
        else:
            problems.append("not found in the frozen statement: " + label)

    # recompute the budget from the statement and compare with the scan script
    scan = pathlib.Path(args.scan) if args.scan else pathlib.Path(__file__).with_name(
        "red2_check_all_layers_at_miss.py")
    if scan.exists():
        shift = int(m_budget.group(1)) if m_budget else 16
        primes = sieve(200000)
        for N in (1000, 5000, 20000):
            pi_n = bisect.bisect_left(primes, N)
            expected = pi_n / math.log(math.log(N + shift))
            out = subprocess.run(
                [sys.executable, str(scan), "--max-n", str(N), "--targets", str(N)],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
            )
            row = [r for r in out.stdout.splitlines() if re.match(r"^\s*%d\s" % N, r)]
            if not row:
                problems.append("scan script produced no row for N = %d" % N)
                continue
            fields = row[0].split()
            got = float(fields[2])
            if abs(got - expected) > 0.05:
                problems.append("budget mismatch at N = %d: scan %r vs statement %r"
                                % (N, got, expected))
            else:
                notes.append("budget at N = %d agrees with the statement: %.4f" % (N, got))
    else:
        notes.append("scan script not found, skipped the end-to-end budget comparison")

    print("== notes ==")
    for n in notes:
        print("  " + n)
    if problems:
        print("== mismatch ==")
        for p in problems:
            print("  " + p)
        return 1
    print("== parameters agree with the frozen statement ==")
    return 0


if __name__ == "__main__":
    sys.exit(main())
