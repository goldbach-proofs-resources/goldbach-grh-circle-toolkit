"""An 18-state two-symbol capacity comparator, NOT a blank-tape Goldbach machine.

Input: c unary ticks, three blanks, interleaved binary a and n (low bits first).
Halt R1 iff c*a < n, P0 on equality, E0 on underflow. Only a sufficient test
for excluding a proposed invariant class. See the accompanying research note.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass
from math import gcd, lcm


# Rows A..R; read 0 then 1. No stay operation or additional tape symbols.
TABLE = (
    ("0RB", "1LA"),  # A: find the left end of the remaining unary counter
    ("0RN", "0RC"),  # B: consume one tick, or enter the final zero test
    ("0RF", "1RC"),  # C: return; F0 H0 cross the last two guard zeros
    ("0LK", "1RF"),  # D: next column, no borrow
    ("---", "1RG"),  # E: borrow past the last column
    ("0RH", "1RI"),  # F: read a_i, no borrow
    ("0RI", "1RJ"),  # G: read a_i, with borrow
    ("0RD", "1RD"),  # H: subtract 0 from the residual bit
    ("1RE", "0RD"),  # I: subtract 1
    ("0RE", "1RE"),  # J: subtract 2
    ("0LL", "1LL"),  # K, L, M: rewind by triples
    ("0LM", "1LM"),
    ("0LA", "1LK"),
    ("0RO", "1RO"),  # N, O: pass the two remaining guard zeros
    ("0RP", "1RP"),
    ("---", "1RQ"),  # P: no nonzero residual found
    ("0RR", "1RR"),  # Q: skip a_i
    ("0RP", "---"),  # R: positive residual
)


@dataclass(frozen=True)
class Result:
    verdict: str
    state: str
    head: int
    steps: int


def encode(c, a, n):
    if c < 1 or min(a, n) < 0:
        raise ValueError("expected c >= 1 and a,n >= 0")
    width = max(1, a.bit_length(), n.bit_length())
    if c + 3 + 3 * width > 4_000_000:
        raise ValueError("input exceeds the simulator's tape allocation budget")
    bits = zip(f"{a:0{width}b}"[::-1], f"{n:0{width}b}"[::-1])
    return "1" * c + "000" + "".join("1" + u + v for u, v in bits), c - 1


def run(c, a, n, limit=1_000_000):
    if limit < 0:
        raise ValueError("negative step limit")
    word, head = encode(c, a, n)
    # The transition table touches just one blank on either side of this input.
    tape = bytearray("0" + word + "0", "ascii")
    state = "A"
    for t in range(limit + 1):
        if not -1 <= head <= len(word):
            raise AssertionError("unexpected head excursion")
        action = TABLE[ord(state) - 65][tape[head + 1] - 48]
        if action == "---":
            verdict = "EXCLUDED" if state == "R" else "INCONCLUSIVE"
            return Result(verdict, state, head, t)
        if t == limit:
            return Result("STEP_LIMIT", state, head, t)
        tape[head + 1] = ord(action[0])
        head += 1 if action[1] == "R" else -1
        state = action[2]


def row_cap(degrees, moduli):
    if any(d < 0 for d in degrees) or any(m < 1 for m in moduli):
        raise ValueError("expected nonnegative degrees and positive moduli")
    D, M = sum(degrees), lcm(2, *moduli)
    ell = 2
    while gcd(M, ell) != 1:
        ell += 1
    runs = 2 * D + 1
    C = (M // 2) * runs * (ell - 1) + (ell - 1) // 2
    return D, M, ell, runs, C


def bounds(k, b):
    if not (3 <= k <= 1_000_000 and 1 <= b < k):
        raise ValueError("expected 3 <= power <= 1000000 and 1 <= cutoff < power")
    X = 1 << k
    return X // 2 - 2, (1 << b) + (2 * X - 2) // b


def compact_int(value):
    return value if value.bit_length() <= 512 else {"bits": value.bit_length()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--table", action="store_true", help="export rows A..R")
    source.add_argument("--raw", type=int, nargs=3, metavar=("C", "A", "N"),
                        help="compare C*A < N only; no claim about the inputs")
    source.add_argument("--degrees", type=int, nargs="+", help="q-degrees of sign tests")
    source.add_argument("--rule", help="candidate invariant, e.g. 'p >= q'")
    parser.add_argument("--moduli", type=int, nargs="+", help="fixed periods for --degrees")
    parser.add_argument("--through", type=int, help="finite --rule check, default 64")
    parser.add_argument("--power", type=int, help="X = 2^power; default 8(C+1)")
    parser.add_argument("--cutoff", type=int, help="small primes up to 2^cutoff; default power//2")
    parser.add_argument("--limit", type=int, default=1_000_000, help="TM step budget")
    parser.add_argument("--show-tape", action="store_true", help="include encoded input and initial head")
    args = parser.parse_args()
    if args.through is not None and args.rule is None:
        parser.error("--through needs --rule")
    if args.moduli and args.degrees is None:
        parser.error("--moduli needs --degrees")
    if args.raw or args.table:
        if args.power is not None or args.cutoff is not None:
            parser.error("power/cutoff only apply to --degrees and --rule")
    if args.table:
        for row in TABLE:
            print(*row)
        return
    report = {"mode": "raw" if args.raw else "rule" if args.rule is not None else "degrees"}
    try:
        if args.raw:
            c, a, n = args.raw
        else:
            degrees, moduli = args.degrees, args.moduli or []
            if args.rule is not None:
                from rules import find_violation, parse_rule
                rule = parse_rule(args.rule)
                degrees, moduli = rule.degrees, rule.moduli
                through = 64 if args.through is None else args.through
                report["finite_check"] = {"through": through, "violation": find_violation(rule, through)}
            D, M, ell, runs, c = row_cap(degrees, moduli)
            k = 8 * (c + 1) if args.power is None else args.power
            b = k // 2 if args.cutoff is None else args.cutoff
            n, a = bounds(k, b)
            report["class"] = dict(D=D, M=M, ell=ell, runs=runs, power=k, cutoff=b)
        result = run(c, a, n, args.limit)
        report["input"] = dict(C=c, A=compact_int(a), N=compact_int(n))
        report["machine"] = asdict(result)
        if args.show_tape:
            word, head = encode(c, a, n)
            report["tape"] = {"bits": word, "start": "A", "head": head}
        print(json.dumps(report, indent=2))
    except ValueError as err:
        parser.error(str(err))
    if result.verdict == "STEP_LIMIT":
        raise SystemExit(2)


if __name__ == "__main__":
    main()
