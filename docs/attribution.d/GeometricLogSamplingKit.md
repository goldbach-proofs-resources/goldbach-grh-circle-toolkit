# GeometricLogSamplingKit

Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Source and scope

Adapted by JHFYZ from the [rounding argument](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d45ad830d6f08a31438bc97e73652f840896368d/lean/Conjectures/TriangleLogSaving/Wk02.lean#L1189-L1210) and [finite sampling comparison](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d45ad830d6f08a31438bc97e73652f840896368d/lean/Conjectures/TriangleLogSaving/Wk02.lean#L1300-L1454) in the public WK02 proof, merged in [goldbach-proofs PR #16118](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16118) at [`d45ad830d6f08a31438bc97e73652f840896368d`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d45ad830d6f08a31438bc97e73652f840896368d). Both repositories use the [Apache License 2.0](../../LICENSE).

The [module](../../lean/GoldbachCircleToolkit/GeometricLogSamplingKit.lean) isolates the interval covering and packing arguments. It allows any real ratio `q > 1`, a scaled grid, an arbitrary positive window and two measurable sets. Integrating `1 / t` gives the exact factor `Real.log q` per complete cell. The one-sided results separate the coverage and spacing hypotheses. The [examples](../../lean/Examples/GeometricLogSamplingKitDemo.lean) apply both bounds to different thresholds and evaluate one complete cell.

The upstream zero-counting and pair-correlation arguments are outside this adaptation. The sole dependency is Mathlib. No external axioms are added.

## Generation and review

- Contributor account `JHFYZ`.
- Generation model `gpt-6.3-astra` with Codex `0.180.0-alpha.5.1`.
- The contributor authorized publication of this adaptation of public work. No line-by-line human review is claimed. The pull request reports the compilation and axiom checks.
