"""Positive rational couplings with a prescribed sum or Latin square.

Each output row [x, y, z, w] assigns probability w / total to (x,y,z).
The proof and input conventions are in docs/attribution.d/FiniteProductCoupling.md.
"""

import argparse
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path

# The dense solve is cubic in the size of the alphabet.
MAX_ORDER = 96


class Inconclusive(ValueError):
    """The selected linear system did not give a positive certificate."""


def _order(n):
    if not 1 <= n <= MAX_ORDER:
        raise ValueError(f"order must be between 1 and {MAX_ORDER}")


def product_table(orders, target=0):
    """Complete x + y + z = target in a product of cyclic groups.

    Labels are positions in lexicographic order, starting at zero.
    """
    orders = tuple(orders)
    if not orders or any(type(d) is not int or d < 1 for d in orders):
        raise ValueError("orders must be positive integers")
    n = prod(orders)
    _order(n)
    if type(target) is not int or not 0 <= target < n:
        raise ValueError("target outside the group")
    moduli = tuple(d for d in orders if d != 1)
    points = list(product(*(range(d) for d in moduli)))
    labels = {x: i for i, x in enumerate(points)}
    t = points[target]

    def third(x, y):
        return labels[tuple((a - b - c) % d for a, b, c, d in zip(t, x, y, moduli))]

    return [[third(x, y) for y in points] for x in points]


def _solve(rows):
    """Solve an integer augmented system with positive definite left block.

    Bareiss elimination keeps the forward pass integral. Positive leading
    principal minors give nonzero pivots in this ordering.
    """
    m = len(rows)
    previous = 1
    for i, pivot_row in enumerate(rows):
        pivot = pivot_row[i]
        if pivot <= 0:
            raise Inconclusive("singular marginal system")
        for row in rows[i + 1:]:
            a = row[i]
            for j in range(i + 1, m + 1):
                row[j], remainder = divmod(pivot * row[j] - a * pivot_row[j], previous)
                if remainder:
                    raise ArithmeticError("inexact elimination")
            row[i] = 0
        previous = pivot
    x = [Fraction(0)] * m
    for i in reversed(range(m)):
        row = rows[i]
        residual = row[-1] - sum(row[j] * x[j] for j in range(i + 1, m))
        x[i] = Fraction(residual, row[i])
    return x


class Instance:
    """Restrict a Latin square to three independently specified alphabets."""

    def __init__(self, table, omissions=((), (), ())):
        if not isinstance(table, (list, tuple)):
            raise ValueError("expected a square array")
        n = len(table)
        _order(n)
        labels = set(range(n))
        for row in table:
            if (not isinstance(row, (list, tuple)) or len(row) != n
                    or any(type(i) is not int for i in row) or set(row) != labels):
                raise ValueError("every row must permute the integer labels")
        if any(set(col) != labels for col in zip(*table)):
            raise ValueError("every column must permute the integer labels")
        if len(omissions) != 3:
            raise ValueError("expected three lists of omissions")
        self.parts = []
        for missing in omissions:
            if any(type(i) is not int or i not in labels for i in missing):
                raise ValueError("omission outside the alphabet")
            if len(missing) != len(set(missing)):
                raise ValueError("repeated omission")
            kept = sorted(labels.difference(missing))
            if not kept:
                raise ValueError("each alphabet must be nonempty")
            self.parts.append(kept)
        a, b, c = self.parts
        last = set(c)
        self.edges = [(x, y, table[x][y]) for x in a for y in b if table[x][y] in last]
        self.dense = 7 * max(n - len(part) for part in self.parts) <= n

    def check(self, certificate):
        """Check exact support, positivity and all one-coordinate marginals."""
        if not isinstance(certificate, dict):
            raise ValueError("expected a certificate object")
        total, rows = certificate.get("total"), certificate.get("triples")
        if type(total) is not int or total < 1 or not isinstance(rows, list):
            raise ValueError("expected positive integer total and list of triples")
        unseen = set(self.edges)
        sums = [dict.fromkeys(part, 0) for part in self.parts]
        for row in rows:
            if (not isinstance(row, list) or len(row) != 4
                    or any(type(i) is not int for i in row) or row[3] <= 0):
                raise ValueError("expected three integer labels and a positive integer weight")
            edge = tuple(row[:3])
            if edge not in unseen:
                raise ValueError("illegal or duplicate triple")
            unseen.remove(edge)
            for marginal, label in zip(sums, edge):
                marginal[label] += row[3]
        if unseen:
            raise ValueError("missing legal triple")
        for marginal in sums:
            if any(mass * len(marginal) != total for mass in marginal.values()):
                raise ValueError("incorrect marginal or total")

    def construct(self):
        """Find and check a positive certificate. Guaranteed when self.dense."""
        # Remove the last equations of parts B,C. In each part the sum
        # of all its equations gives the same total mass.
        sizes = [len(part) for part in self.parts]
        scale = lcm(*sizes)
        index = {}
        rhs = []
        for j, part in enumerate(self.parts):
            for label in (part if j == 0 else part[:-1]):
                index[j, label] = len(rhs)
                rhs.append(scale // sizes[j])
        # D is the remaining vertex-by-triple incidence matrix. Each
        # column has at most three ones. Accumulate D D^T column by column.
        gram = [[0] * len(rhs) + [b] for b in rhs]
        columns = []
        for edge in self.edges:
            col = [index[p] for p in enumerate(edge) if p in index]
            columns.append(col)
            for i in col:
                for j in col:
                    gram[i][j] += 1
        potential = _solve(gram)
        weights = [sum(potential[i] for i in col) for col in columns]
        if any(w <= 0 for w in weights):
            raise Inconclusive("nonpositive weight in this construction")
        denominator = lcm(*(w.denominator for w in weights))
        integers = [int(w * denominator) for w in weights]
        common = gcd(*integers)
        certificate = {
            "total": scale * denominator // common,
            "triples": [[*edge, w // common] for edge, w in zip(self.edges, integers)],
        }
        self.check(certificate)
        return certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--orders", nargs="+", type=int, help="orders of cyclic factors")
    source.add_argument("--latin", type=Path, help="JSON array giving z at row x, column y")
    parser.add_argument("--target", type=int, help="group sum label, default 0")
    for side in "abc":
        parser.add_argument("--omit-" + side, nargs="+", type=int, default=[],
                            help="labels to exclude from part " + side.upper())
    parser.add_argument("--check", type=Path, help="check a JSON certificate instead of solving")
    args = parser.parse_args()
    try:
        if args.latin is not None:
            if args.target is not None:
                parser.error("--target requires --orders")
            table = json.loads(args.latin.read_text(encoding="utf-8"))
        else:
            table = product_table(args.orders, 0 if args.target is None else args.target)
        instance = Instance(table, (args.omit_a, args.omit_b, args.omit_c))
        if args.check is not None:
            instance.check(json.loads(args.check.read_text(encoding="utf-8")))
            print(json.dumps({"valid": True, "legal_triples": len(instance.edges)}))
        else:
            print(json.dumps(instance.construct()))
    except Inconclusive as error:
        print(json.dumps({"status": "inconclusive", "reason": str(error)}))
        return 1
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
