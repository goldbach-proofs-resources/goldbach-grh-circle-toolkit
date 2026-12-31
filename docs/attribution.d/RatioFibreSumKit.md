# RatioFibreSumKit

Compute the joint distribution of the ratio and a linear difference of two nonzero finite-field elements.

The exceptional ratio contributes only at difference zero. Every other ratio occurs once at every nonzero difference. Joint weights may take values in any additive commutative monoid. A ring-valued test function of total sum zero then recovers a selected weight up to the total mass.

The main identity keeps both coordinates and arbitrary joint weights. The usual inverse-character Jacobi sum is one special case.

## Application

A mixed multiplicative and additive character sum gives the field size times the character evaluated at the chosen slope. No characteristic-zero assumption on the target is needed.

Import `GoldbachCircleToolkit.RatioFibreSumKit` and open `GoldbachCircleToolkit.RatioFibreSum`.
Start with [`sum_ratio_difference`](../../lean/GoldbachCircleToolkit/RatioFibreSumKit.lean).
The [worked example](../../lean/Examples/RatioFibreSumKitDemo.lean) uses `mixed_character_sumDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-inverse-pair-fibre-sum`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/RatioFibreSumKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
