#!/usr/bin/env python3
"""Generate or audit four-slot certificates for intersecting sets of active rows.

Only the intersecting branch is checked. Nested active rows must have equal
coefficients in the application. See docs/attribution.d/four_slot_screens.md.
"""

# Copyright (c) 2026 YueNing0327. SPDX-License-Identifier: Apache-2.0
# Adapted from the contributor's Python prototype. The method draws on
# carl-joseph-lee's OH05 frames, coverage and separation arguments:
# https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/5278f296b90cfcee95b6eac4669181c8904a5908/lean/Conjectures/TriangleLogSaving/Oh05
# No upstream source code or certificate tables are included.

from __future__ import annotations

import argparse
import heapq
import json
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from typing import Iterator

Vector = tuple[int, ...]
Slot = tuple[int, ...]
Screen = tuple[Slot, ...]

# The same deterministic completion is used in generation and replay.
# Failure with these padding vectors does not establish impossibility.
PADDING = ((1, 3, 5, 7, 11), (3, 1, 9, 3, 13), (7, 11, 3, 2, 9), (101, 93, 89, 67, 157))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def normal(columns: tuple[Vector, ...]) -> Vector:
    """Signed 4-by-4 minors of a 5-by-4 matrix, using integer arithmetic."""
    def minors(a: Vector, b: Vector) -> dict[tuple[int, int], int]:
        return {(i, j): a[i] * b[j] - a[j] * b[i] for i, j in combinations(range(5), 2)}

    f = minors(columns[0], columns[1])
    g = minors(columns[2], columns[3])
    result = []
    for t in range(5):
        i, j, k, l = (r for r in range(5) if r != t)
        det = (f[i, j] * g[k, l] - f[i, k] * g[j, l] + f[i, l] * g[j, k]
               + f[k, l] * g[i, j] - f[j, l] * g[i, k] + f[j, k] * g[i, l])
        result.append((-1) ** t * det)
    return tuple(result)


def dot(a: Vector, b: Vector) -> int:
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3] + a[4]*b[4]


class Table:
    def __init__(self, design: dict, vectors: list):
        require(isinstance(design, dict) and isinstance(design.get("rows"), list),
                "design must be an object with a rows array")
        rows = design["rows"]
        self.n = n = len(rows)
        require(n > 5, "expected more than five rows")
        require(all(isinstance(row, list) and row and all(type(x) is int for x in row)
                    and len(set(row)) == len(row) for row in rows),
                "each row must be a nonempty array of distinct integer coordinates")
        self.rows = [frozenset(row) for row in rows]
        require(len(set(self.rows)) == n, "rows must be distinct")
        require(set().union(*self.rows) == set(range(n - 5)),
                "rows must cover exactly the coordinates 0 through n-6")
        require(isinstance(vectors, list) and len(vectors) == n
                and all(isinstance(v, list) and len(v) == 5
                        and all(type(x) is int for x in v) for v in vectors),
                "expected an n by 5 integer relation matrix")
        self.vectors = [tuple(v) for v in vectors]
        for x in range(n - 5):
            for j in range(5):
                total = sum(-v[j] if x in row else v[j] for row, v in zip(self.rows, self.vectors))
                require(total == 0, f"balance failed for coordinate {x}, relation {j}")

        self.parent = []
        self.neighbors = []
        for i, row in enumerate(self.rows):
            parents = [j for j, other in enumerate(self.rows) if row < other]
            require(len(parents) <= 1, f"row {i} has more than one strict parent")
            self.parent.append(parents[0] if parents else i)
            self.neighbors.append({j for j, other in enumerate(self.rows)
                                   if i != j and not row.isdisjoint(other)})

    def groups(self) -> Iterator[Screen]:
        """Every clique once, including the empty clique, with whole slots."""
        def visit(clique: tuple[int, ...], candidates: set[int]) -> Iterator[Screen]:
            slots = defaultdict(list)
            for i in clique:
                parent = self.parent[i]
                slots[parent if parent in clique else i].append(i)
            require(len(slots) <= 4, f"more than four slots needed for {clique}")
            require(all(len(slot) <= 2 for slot in slots.values()),
                    f"slot exceeds two rows in {clique}")
            yield tuple(sorted(tuple(slot) for slot in slots.values()))
            for i in sorted(candidates):
                following = {j for j in candidates & self.neighbors[i] if j > i}
                yield from visit(clique + (i,), following)

        yield from visit((), set(range(self.n)))

    def parse_screen(self, raw: list | Screen) -> Screen:
        require(isinstance(raw, (list, tuple)) and 1 <= len(raw) <= 4,
                "each screen must contain one to four slots")
        used = set()
        slots = []
        for slot in raw:
            require(isinstance(slot, (list, tuple)) and len(slot) in (1, 2), "invalid slot length")
            for i in slot:
                require(type(i) is int and 0 <= i < self.n, "invalid row index")
                require(i not in used, "slots overlap")
                used.add(i)
            if len(slot) == 2:
                a, b = (self.rows[i] for i in slot)
                require(a < b or b < a, "two-row slot is not strictly nested")
            slots.append(tuple(sorted(slot)))
        return tuple(sorted(slots))

    def valid(self, screen: Screen) -> bool:
        """Check independence and the erased-column test for disjoint slots."""
        columns = tuple(tuple(sum(self.vectors[i][j] for i in slot) for j in range(5))
                        for slot in screen)
        matrix = columns + PADDING[len(screen):]
        w = normal(matrix)
        if not any(w) or any(dot(w, col) != 0 for col in matrix):
            return False
        # An erased row can occupy its own singleton slot, but *neither*
        # row of a two-row slot may use that exception.
        singletons = {s[0] for s in screen if len(s) == 1}
        return all((dot(w, v) == 0) == (i in singletons) for i, v in enumerate(self.vectors))


def subsets(screen: Screen) -> Iterator[Screen]:
    for k in range(len(screen) + 1):
        yield from combinations(screen, k)


def maximal_groups(groups: list[Screen]) -> list[Screen]:
    """Discard subsets of whole slots, never individual rows of a pair."""
    covered = set()
    result = []
    for group in sorted(groups, key=lambda g: (-len(g), g)):
        if group not in covered:
            result.append(group)
            covered.update(subsets(group))
    return result


def pack(table: Table, groups: list[Screen]) -> tuple[list[Screen], int]:
    """Greedily share a screen between triples with two identical slots."""
    triples = [group for group in groups if len(group) == 3]
    screens = [group for group in groups if len(group) != 3]
    bins = defaultdict(list)
    for i, group in enumerate(triples):
        for pair in combinations(group, 2):
            bins[pair].append(i)
    labels = [{r for s in group for r in s} for group in triples]
    adjacent = [set() for _ in triples]
    for pair, ids in bins.items():
        shared = {r for s in pair for r in s}
        for i, j in combinations(ids, 2):
            if labels[i] & labels[j] == shared:
                adjacent[i].add(j)
                adjacent[j].add(i)

    # Prefer a triple with the fewest remaining partners; break ties by ID.
    queue = [(len(a), i) for i, a in enumerate(adjacent)]
    heapq.heapify(queue)
    done = set()

    def remove(i: int) -> None:
        done.add(i)
        for j in adjacent[i]:
            adjacent[j].remove(i)
            heapq.heappush(queue, (len(adjacent[j]), j))
        adjacent[i].clear()

    tried = 0
    while queue:
        degree, i = heapq.heappop(queue)
        if i in done or degree != len(adjacent[i]):
            continue
        for j in sorted(adjacent[i], key=lambda j: (len(adjacent[j]), j)):
            union = tuple(sorted(set(triples[i] + triples[j])))
            tried += 1
            if table.valid(union):
                screens.append(union)
                remove(j)
                break
        else:
            screens.append(triples[i])
        remove(i)
    return sorted(screens), tried


def audit(table: Table, groups: list[Screen], screens: list) -> dict:
    """Verify a cover directly, without trusting or rerunning the planner."""
    require(isinstance(screens, list), "certificate must be an array of screens")
    covered = set()
    for index, raw in enumerate(screens):
        screen = table.parse_screen(raw)
        require(table.valid(screen), f"invalid screen {index}: rank or erased-column test failed")
        covered.update(subsets(screen))
    for group in groups:
        require(group in covered, f"uncovered active group: {group}")
    return {
        "rows": table.n,
        "points": table.n - 5,
        "cliques": len(groups),
        "eligible_clique_erasure_pairs": sum(
            table.n - sum(map(len, group)) for group in groups
        ),
        "selected_screens": len(screens),
        "selected_widths": dict(Counter(map(len, screens))),
        "baseline_group_dot_tests": len(groups) * table.n,
        "merged_group_dot_tests": len(screens) * table.n,
        "reduction_fraction": round(1 - len(screens) / len(groups), 6),
        "strict_scalar_audit_passed": True,
    }


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def write_result(directory: Path, inputs: tuple[Path, ...], screens: list[Screen], result: dict) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    book = directory / "screens.json"
    summary = directory / "summary.json"
    for path in (book, summary):
        require(not path.is_symlink(), f"output is a symbolic link: {path}")
        if path.exists():
            require(path.is_file(), f"not a regular output file: {path}")
            require(not any(path.samefile(src) for src in inputs), f"output would replace input: {path}")
    if book.exists() and summary.exists():
        require(not book.samefile(summary), "the two outputs must be distinct files")
    book.write_text(json.dumps(screens, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    summary.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--design", type=Path, required=True, help="JSON object with rows")
    parser.add_argument("--vectors", type=Path, required=True, help="JSON array of n integer 5-vectors")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="write screens.json and summary.json in this directory")
    mode.add_argument("--audit", type=Path, help="verify an existing screens.json (read only)")
    args = parser.parse_args()
    try:
        table = Table(read_json(args.design), read_json(args.vectors))
        groups = list(table.groups())
        if args.audit is not None:
            result = audit(table, groups, read_json(args.audit))
        else:
            maximal = maximal_groups(groups)
            screens, tried = pack(table, maximal)
            result = audit(table, groups, screens)
            result.update(undominated=len(maximal), pairs_attempted=tried)
            write_result(args.out, (args.design, args.vectors), screens, result)
        print(json.dumps(result))
        return 0
    except (OSError, ValueError, RecursionError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
