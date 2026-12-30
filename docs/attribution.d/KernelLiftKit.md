# KernelLiftKit

Characterize the lifts giving product coordinates on the kernel of a composite linear map.

The lifted map into the intermediate module must be injective and hit exactly the intersection of the second kernel with the first range. Neither surjectivity of the first map nor a lift of the entire second kernel is needed. The formulas determine both coordinates of the inverse.

The lift can be restricted to the reachable part of the kernel. This is more flexible than requiring a section on the whole target.

## Application

A map missing one axis still gives a splitting. The first coordinate of the inverse must subtract the chosen lift.

Import `GoldbachCircleToolkit.KernelLiftKit` and open `GoldbachCircleToolkit.KernelLift`.
Start with [`exists_kernel_equiv_iff`](../../lean/GoldbachCircleToolkit/KernelLiftKit.lean).
The [worked example](../../lean/Examples/KernelLiftKitDemo.lean) uses `partial_rangeDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-missing-line-extension`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/KernelLiftKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
