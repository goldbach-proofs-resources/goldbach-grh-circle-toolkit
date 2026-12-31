"""Exact finite-window statistics for equal power sums of ordered triples."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


def multiplicity(triple):
    """Count distinct permutations of a sorted triple."""
    return 6 // prod(factorial(n) for n in Counter(triple).values())


def collision_stats(M, k):
    """Count ordered collisions and their subset with six distinct coordinates."""
    fiber_sizes = Counter()
    injective_fibers = defaultdict(list)
    joint_fibers = Counter()
    powers = [i**k for i in range(M + 1)]
    squares = [i*i for i in range(M + 1)]
    for triple in combinations_with_replacement(range(1, M + 1), 3):
        weight = multiplicity(triple)
        power_sum = sum(powers[i] for i in triple)
        square_sum = sum(squares[i] for i in triple)
        fiber_sizes[power_sum] += weight
        joint_fibers[power_sum, square_sum] += weight
        if weight == 6:
            mask = sum(1 << i for i in triple)
            injective_fibers[power_sum].append((mask, square_sum))
    disjoint_ordered = 0
    defect_bands = Counter()
    for fiber in injective_fibers.values():
        for (left, left_sq), (right, right_sq) in combinations(fiber, 2):
            if left & right:
                continue
            # Each canonical triple has six permutations and either can come first.
            disjoint_ordered += 72
            defect = abs(left_sq - right_sq)
            if defect**8 > M:
                # An unordered pair of ordered triples has 36 permutations.
                defect_bands[defect.bit_length() - 1] += 36
    return {
        "M": M,
        "k": k,
        "ordered_equal_pairs": sum(n * (n - 1) for n in fiber_sizes.values()),
        "ordered_distinct6_pairs": disjoint_ordered,
        "unordered_distinct6_pairs_by_defect_band": dict(sorted(defect_bands.items())),
        "joint_fiber_cells": len(joint_fibers),
        "joint_fiber_max": max(joint_fibers.values(), default=0),
        "joint_fiber_ordered_pairs": sum(n * (n - 1) for n in joint_fibers.values()),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--M", type=int, required=True, help="Upper endpoint of the integer window")
    parser.add_argument("--power", type=int, default=4, help="Positive power for the equality test")
    args = parser.parse_args(argv)
    if args.M < 1 or args.power < 1:
        parser.error("M and power must be positive")
    print(json.dumps(collision_stats(args.M, args.power), indent=2))


if __name__ == "__main__":
    main()
