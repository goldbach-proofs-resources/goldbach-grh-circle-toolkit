# EqualizerFibreKit

Parametrize nonempty fibres of the pointwise quotient of two group homomorphisms by their equalizer subgroup.

The codomain can be noncommutative. Left translation by one solution parametrizes the fibre. Counting gives the image size times the equalizer size for finite source groups, without normality or assuming the quotient function is a homomorphism.

## Application

A constrained commutator relation with a fixed tail has as many solutions as the centralizer inside the prescribed subgroup, once a solution exists.

Import `GoldbachCircleToolkit.EqualizerFibreKit` and open `GoldbachCircleToolkit.EqualizerFibre`.
Start with [`fibreEquiv`](../../lean/GoldbachCircleToolkit/EqualizerFibreKit.lean).
The [worked example](../../lean/Examples/EqualizerFibreKitDemo.lean) uses `commutatorTailDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-triality-handle-obstruction`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/EqualizerFibreKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
