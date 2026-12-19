# BinaryLayerResidueKit

Contributed by @hoot22 under [Apache-2.0](../../LICENSE). [Module](../../lean/GoldbachCircleToolkit/BinaryLayerResidueKit.lean) · [Examples](../../lean/Examples/BinaryLayerResidueKitDemo.lean). Written with OpenAI Codex (specific model version not exposed; Codex CLI 0.179.0-alpha.5.1). Pure Mathlib, standard axioms only.

This module imports [BinaryWeightSplitKit](../../lean/GoldbachCircleToolkit/BinaryWeightSplitKit.lean) (#883) and uses its `w`, `wDouble`, `wOdd` and `complement` directly. The shared complement proof adapts the digit recursion by @uctpexx-hs in CGandGameEngineLearner/goldbach-proofs, Apache-2.0, commit `9ec60d43eecb44be94f01e8fe946545ecfcaaf44` (no separate file notice). The block and residue constructions were developed here. They prove existence, not quantitative equidistribution. Compare `Conjectures.Goldbach.BwBinaryMod3Equidist` for Fourier estimates in a different formulation; it is not imported. The `splitBinaryLayerDemo` example passes a layer witness to `BinaryWeightSplit.splitZero` without a conversion lemma.

## How the bounds work

For an odd positive modulus `m ≤ 2^k`, concatenate two complementary blocks with half-lengths `k` and `k+1`. They contribute exactly `2k+1` ones and the same number of zeroes. The coefficients satisfy `(2^(k+1)−1) − 2(2^k−1) = 1`. The block shift is invertible modulo `m`, so varying the blocks reaches every residue. Padding gives `fullLayer` for words with at least `2k+1` bits of each kind, allowing leading zeroes.

`dyadicPair` first prescribes weights `r,s ≥ 2k+2` in a sum `2^t`, where `r+s ≤ t+1`. `pairAtWeights` attaches arbitrary `h`-bit suffixes `u,v`; the final weights are `r+w u` and `s+w v`. Two target classes must add up to the target sum modulo `m`. Carries between the two suffixes are allowed. The bounds are sufficient, not advertised as optimal.
