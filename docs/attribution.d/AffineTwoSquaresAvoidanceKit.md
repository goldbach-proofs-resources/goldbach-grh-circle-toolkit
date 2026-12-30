# AffineTwoSquaresAvoidanceKit

Copyright (c) 2026 JHFYZ. All rights reserved.
Released under the [Apache License 2.0](../../LICENSE).

## Scope

Given a finite family of equations `aᵢ n + bᵢ = x² + y² + cᵢ` over the natural numbers, assume each slope `aᵢ` is positive. The [main theorem](../../lean/GoldbachCircleToolkit/AffineTwoSquaresAvoidanceKit.lean) finds a subprogression of any prescribed arithmetic progression of positive modulus on which none of the equations has a solution. The separate constants on both sides allow a signed shift without truncated subtraction.

A prime congruent to 3 modulo 4 divides both coordinates whenever it divides their sum of squares. Hence that sum cannot be congruent to the prime modulo its square. For each equation, choose such a prime larger than the current modulus and the slope. Invert the slope modulo the prime square and combine this new residue with the previous one by the Chinese remainder theorem.

The [example](../../lean/Examples/AffineTwoSquaresAvoidanceKitDemo.lean) produces arbitrarily long gaps between sums of two squares, with the first integer of the gap in a chosen residue class and above a chosen bound.

## Sources and review

This is an original formalization of the classical congruence argument by contributor `JHFYZ`. It uses Mathlib's results on primes in arithmetic progressions, quadratic residues and the Chinese remainder theorem. Mathlib is the only dependency. No third-party source code was copied and no extra axioms were introduced.

The contributor authorized this publication. The code was generated with `gpt-6.3-astra` in Codex `0.180.0-alpha.5.1`. No line-by-line human review is claimed. The pull request records the automated checks.
