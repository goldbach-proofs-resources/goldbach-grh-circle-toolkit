# SortedPairSumKit

This module formalizes the elementary partition of a finite square into
`x <= y` and `y < x`, followed by an exchange of coordinates in the strict
triangle. The original selector may be asymmetric and the kernel need not
be symmetric. Both are transposed explicitly in the second orientation.
The diagonal is counted once.

The orientation helpers retain coordinatewise increasing restrictions and
transfer a lower bound for the larger coordinate to the inner variable.
The norm theorem aggregates supplied bounds for the two different row
sums. It does not supply an analytic cancellation estimate or allow a
bound for a complete signed sum to be restricted to an arbitrary subset.

The method is classical finite reindexing and is not claimed as a new
mathematical discovery. The Lean formalization was independently authored
for this toolkit by GitHub contributor `hongwei-2026`, with OpenAI Codex
assistance, using Mathlib's finite sums, order and norm APIs. No external
proof source or private task-specific proof code is copied into this module.

The contribution is distributed under the repository's Apache-2.0 license.
The worked examples are in
[SortedPairSumKitDemo.lean](../../lean/Examples/SortedPairSumKitDemo.lean).
