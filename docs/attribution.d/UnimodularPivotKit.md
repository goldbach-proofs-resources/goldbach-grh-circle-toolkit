# UnimodularPivotKit

Replace a row of generators modulo an ideal by a weighted pivot using cross minors and a unimodular linear combination.

A weighted combination of the comparison row must equal one modulo the ideal. Checking the minors against that finite subfamily suffices to recognize proportionality throughout an arbitrary row. The coefficient is unique modulo the ideal, and its principal ideal generates the same sum with the given ideal.

## Application

Weights minus one and one combine the comparison entries 2 and 3. Neither entry has to be invertible. The relation 3x − 2y in the ideal lets y − x replace both generators.

Import `GoldbachCircleToolkit.UnimodularPivotKit` and open `GoldbachCircleToolkit.UnimodularPivot`.
Start with [`minors_iff`](../../lean/GoldbachCircleToolkit/UnimodularPivotKit.lean).
The [worked example](../../lean/Examples/UnimodularPivotKitDemo.lean) uses `consecutivePivotDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-node-six-pivot-congruence`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/UnimodularPivotKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
