"""Finite replays for a user-supplied Goldbach table, one transition at a time.

Each row has actions on 0 and 1, e.g. '0R14 1L2' or '0RO 1LC'; --- halts.
--reference checks the specific Cryptids goldbach_19 timings, not a general law.
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import re


def state(s):
    if re.fullmatch(r"[A-Z]", s):
        return ord(s) - ord("A")
    if re.fullmatch(r"[0-9]+", s):
        return int(s)
    raise ValueError(f"invalid state {s!r}")


def parse(text):
    table = []
    for line in text.splitlines():
        if not line.strip():
            continue
        cells = line.split()
        if len(cells) != 2:
            raise ValueError("expected two actions per row")
        for cell in cells:
            if cell == "---":
                table.append(None)
            elif re.fullmatch(r"[01][LR](?:[A-Z]|[0-9]+)", cell):
                table.append((int(cell[0]), 1 if cell[1] == "R" else -1, state(cell[2:])))
            else:
                raise ValueError(f"invalid action {cell!r}")
    if not table or any(c and 2*c[2] >= len(table) for c in table):
        raise ValueError("empty table or out-of-range destination")
    return table


def pair(p, q):
    return set(range(p + q + 3)) - {p + 1}


def output(n):
    return {-1, *range(1, n + 1)}


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def reach(table, start, marks, goals, limit, *, cut=0, crossings=None):
    """Goals map states to exact head-relative supports; ignore other entry visits."""
    tape, s, x = set(marks), start, 0
    for t in range(limit + 1):
        cmd = table[2*s + (x in tape)]
        if t and s in goals and len(tape) == len(goals[s]):
            if all(x + i in tape for i in goals[s]):
                return s, t
        if cmd is None:
            raise ValueError(f"OFF_TARGET_HALT state={s} head={x} steps={t}")
        if t == limit:
            raise TimeoutError(f"STEP_LIMIT steps={t}")
        bit, dx, s = cmd
        (tape.add if bit else tape.discard)(x)
        if crossings is not None and min(x, x + dx) == cut:
            crossings.append((t + 1, chr(65 + s)))
        x += dx


def one_round(table, p, q, limit, entry=14, stop=2, *, crossings=None):
    if p == 1:
        if table[2*stop] is not None:
            raise ValueError("stop on zero has an action: required output cannot halt")
        goals = {stop: output(q + 1)}
    else:
        target = (p + q, 2) if prime(p) and prime(q) else (p - 1, q + 1)
        goals = {entry: pair(*target)}
    return reach(table, entry, pair(p, q), goals, limit, cut=p + 1, crossings=crossings)


def reference(table, limit):
    if len(table) != 38 or table[4] is not None:
        raise ValueError("expected 19 rows and state 2 halting on zero")
    if reach(table, 0, set(), {14: pair(2, 2)}, limit)[1] != 50:
        raise ValueError("expected 50-step boot")
    if one_round(table, 1, 2, limit) != (2, 2):
        raise ValueError("expected two-step C(1,2) halt")
    print("boot=50; C(1,2) halt=2; columns q=2,4,8,24; 1=advance, 0=halt")
    times = ((43, 67, 151, 807), (131, 215, 546, 3858),
             (249, 333, 1506, 5967), (455, 539, 1830, 20123))
    for i, p in enumerate((2, 4, 6, 8)):
        row = []
        for j, q in enumerate((2, 4, 8, 24)):
            n = p + q
            s, t = reach(table, 14, pair(p, q), {14: pair(n, 2), 2: output(n)}, limit)
            if (s == 14) != (i >= j) or t != times[i][j]:
                raise ValueError(f"stage mismatch at {(p,q)}: state={s} t={t}")
            row.append(f"{int(s == 14)}/{t}")
        print(f"p={p}:", *row)

    # Independently measure F(n) from a single block, including the exit head.
    cost = {}
    for n in range(2, 33):
        end = {14: set(range(-n-1, -1))} if prime(n) else {15: set(range(-n-1, 0))}
        cost[n] = reach(table, 14, range(n+1), end, limit)[1]
    for p in cost:
        for q in cost:
            expected = cost[p] + 3*p + 9
            if prime(p):
                expected += cost[q] + 3*q + 5 + prime(q)*(2*q + 5)
            t = one_round(table, p, q, limit)[1]
            if t != expected:
                raise ValueError(f"round mismatch at {(p,q)}: {t} != {expected}")
    # Fixed cut between the original separator and right block; times relative to O.
    for q, fourth, repeats, tail in [(7, 83, 8, "KPKJQ"), (9, 97, 6, "KPS")]:
        events = []
        one_round(table, 89, q, limit, crossings=events)
        word = "".join(c for t, c in events)
        if word != "O" + "BM" * repeats + tail:
            raise ValueError(f"unexpected crossing word for C(89,{q})")
        times_b = [t - events[0][0] for t, c in events if c == "B"][:4]
        if times_b != [7, 29, 59, fourth]:
            raise ValueError(f"unexpected B times for C(89,{q}): {times_b}")
        print(f"C(89,{q}): first four B times relative to O={times_b}; word={word}")
    print(f"PASS: {len(cost)**2} one-round timings (2..32) and two crossing traces")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pair", type=int, nargs=2, metavar=("P", "Q"))
    mode.add_argument("--boot", action="store_true")
    mode.add_argument("--reference", action="store_true")
    parser.add_argument("--entry", type=state, default=14)
    parser.add_argument("--stop", type=state, default=2)
    parser.add_argument("--limit", type=int, default=1_000_000, help="per run")
    args = parser.parse_args()
    try:
        table = parse(args.table.read_text(encoding="utf-8-sig"))
        if args.limit < 0 or 2*args.entry >= len(table):
            parser.error("negative limit or out-of-range entry")
        if args.reference:
            if (args.entry, args.stop) != (14, 2):
                parser.error("--reference requires entry 14 and stop 2")
            reference(table, args.limit)
            return
        if args.boot:
            s, t = reach(table, 0, set(), {args.entry: pair(2, 2)}, args.limit)
        else:
            p, q = args.pair
            if p < 1 or q < 2 or args.stop == args.entry or 2*args.stop >= len(table):
                parser.error("require p>=1, q>=2 and a distinct, valid stop")
            s, t = one_round(table, p, q, args.limit, args.entry, args.stop)
        print(f"REACHED state={s} steps={t}")
    except TimeoutError as err:
        parser.exit(3, f"{err}\n")
    except (ValueError, OSError) as err:
        parser.exit(1, f"{err}\n")


if __name__ == "__main__":
    main()
