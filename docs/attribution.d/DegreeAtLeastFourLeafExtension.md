# DegreeAtLeastFourLeafExtension attribution and scope

This module generalizes the degree-four complementary-leaf argument in
DegreeFourLeafExtension.lean. The degree-four source proof was authored by
xsyg490423 and is recorded at the fixed source commit
[fa5012f](https://github.com/xsyg490423/erdos811-rainbow-leaf-extension/commit/fa5012ff8cba74e176f179c762b048ac1e79cee9).
This higher-degree result was developed as a continuation of that work and
uses the toolkit's existing Hall and finite-permutation proof infrastructure.

Copyright (c) 2026 xsyg490423. All rights reserved. Released under Apache 2.0
as described in the repository LICENSE.

## Mathematical scope

For every natural number d >= 4, assume each vertex has exactly d neighbors
in each paired color (i, b), and assume a six-cycle whose six projected
palette colors are distinct. A permutation of the six complementary colors
then gives six distinct outside leaves, with all twelve cycle and leaf edges
receiving distinct paired colors. This is conditional on the supplied core
cycle; it does not prove that such a cycle exists and does not solve the
full Erdős #811 problem.

The assignment score averages to at most 6 * d: the pair-overlap average
is at most 3 * d, and the degree-weighted defect average is at most 3 * d.
Any Hall obstruction would force d <= 8; finite checking of the remaining
degree and subset-size cases excludes all such obstructions.

The proof is checked by Lean 4.36.0 against the toolkit's degree-four module.
Its reported axioms are propext, Classical.choice, and Quot.sound; no sorry
or additional axiom is used.
