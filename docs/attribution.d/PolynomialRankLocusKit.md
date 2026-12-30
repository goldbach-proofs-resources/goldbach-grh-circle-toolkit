# PolynomialRankLocusKit

Find a single principal open on which a finite family of rectangular matrices preserves its ranks under specialization.

A field-valued point supplies nonzero minors. Their product controls the entire family, even when the coefficient ring has zero divisors and the matrix sizes differ. For univariate polynomials the generic ranks are achieved on one cofinite set. Existence of a point outside a finite forbidden set requires an infinite field.

For a degree bound on the sum of rank losses, see [PolynomialRankDropKit](../../lean/GoldbachCircleToolkit/PolynomialRankDropKit.lean). Here the certificate concerns a common locus and permits different matrix shapes.

## Application

Two possibly different parameter values can certify enough incoming and outgoing rank for exactness at a parameter outside any prescribed finite set.

Import `GoldbachCircleToolkit.PolynomialRankLocusKit` and open `GoldbachCircleToolkit.PolynomialRankLocus`.
Start with [`exists_rank_locus`](../../lean/GoldbachCircleToolkit/PolynomialRankLocusKit.lean).
The [worked example](../../lean/Examples/PolynomialRankLocusKitDemo.lean) uses `mixedWitnessExactnessDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-degeneration-homology-bound`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/PolynomialRankLocusKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
