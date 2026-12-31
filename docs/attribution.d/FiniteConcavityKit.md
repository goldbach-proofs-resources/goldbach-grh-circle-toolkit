# FiniteConcavityKit

Copyright (c) 2026 JHFYZ. All rights reserved.
Released under the [Apache License 2.0](../../LICENSE).

## Simultaneous feasibility

The [module](../../lean/GoldbachCircleToolkit/FiniteConcavityKit.lean) treats finitely many continuous real scores on a compact set. It assumes that some attainable score vector dominates each convex combination of two attainable vectors. Under this assumption, one can test simultaneous nonnegativity using strictly positive weights. Each weighted sum may have its own witness.

The proof separates the origin from the closed convex set of vectors dominated by an attainable vector. Compactness allows zero weights by a limiting argument. Clipping the negative coordinates of the separating functional then yields a contradiction.

## Entropy of finite measures

For a vector of nonnegative masses with total mass M, `massEntropy` is M times the Shannon entropy of its normalization, using natural logarithms. Its value is zero when M is zero. The mixture theorem applies to any finite collection with nonnegative coefficients. The proof weights each normalized vector by its contribution to the total mass and applies Jensen's inequality coordinate by coordinate.

The [examples](../../lean/Examples/FiniteConcavityKitDemo.lean) cover concave utilities with individual targets and the entropy of a table after pooling its rows.

## Sources and review

JHFYZ contributed these original formalizations using Mathlib's geometric Hahn–Banach theorem and concavity of the negative product of a real number and its logarithm. Mathlib is the only dependency. No third-party source code or extra axioms were included.

The contributor authorized publication of the general results. Generated with `gpt-6.3-astra` in Codex `0.180.0-alpha.5.1`. The pull request records the automated checks. No line-by-line human review is claimed.
