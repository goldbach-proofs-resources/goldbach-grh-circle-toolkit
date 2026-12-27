# DyadicDigitFourthMomentKit

Contributed by @hoot22 under [Apache-2.0](../../LICENSE), with OpenAI GPT-6 and Codex CLI 0.179.0-alpha.5.1. [Module](../../lean/GoldbachCircleToolkit/DyadicDigitFourthMomentKit.lean) · [Example](../../lean/Examples/DyadicDigitFourthMomentKitDemo.lean)

## Normalization and scope

For a complex marker `s`, the polynomial is the sum of `s^w(a) t^a` over all binary words of length `n`, where `w` counts ones. Divide by the value `(1+s)^n` at 1 and set `z=(1-s)/(1+s)`. The denominator must be nonzero. When `‖z‖ ≤ 1/100`, the sum of fourth powers of moduli at the nonidentity roots of order dividing `2^n` is at most `exp(5 n ‖z‖^4) − 1`. The sum uses counting measure. The empty sum at depth zero is included.

Pairing opposite roots closes the recurrence on the zeroth and two adjacent Fourier coefficients of the fourth power. The three row sums differ from one by at most `‖z‖^4`. Controlling the differences between the three coefficients preserves this order under iteration. The example uses the bound to count samples above a threshold.

## Provenance and related tools

This is a direct finite calculation using Mathlib, including `Nat.digits_add`. No external proof code was incorporated. No priority claim is intended. [BinaryLayerFourierKit](../../lean/GoldbachCircleToolkit/BinaryLayerFourierKit.lean) treats fixed-weight layers and first absolute moments. [DyadicRieszProductKit](../../lean/GoldbachCircleToolkit/DyadicRieszProductKit.lean) treats real cosine products. This module allows complex digit weights near one and estimates the discrete fourth moment after removing the constant mode. It reuses `GoldbachCircleToolkit.BinaryWeightSplit.w` from `BinaryWeightSplitKit` as the shared binary digit weight.
