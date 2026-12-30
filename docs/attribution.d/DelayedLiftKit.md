# DelayedLiftKit

Construct a reverse linear map for an intertwiner when powers cover the desired image and kill the ambiguity of lifting.

A lift need not depend linearly on its input. Applying a map that kills the ambiguity on the allowed submodule gives a unique linear result. For intertwining operators the two composites are prescribed powers. The constructed map lands in the transported submodule, which can differ from the starting one.

## Application

A surjection of modules splits with a prescribed projection when an endomorphism induces the identity on the target and kills the kernel after a delay.

Import `GoldbachCircleToolkit.DelayedLiftKit` and open `GoldbachCircleToolkit.DelayedLift`.
Start with [`reverse_on_submodule`](../../lean/GoldbachCircleToolkit/DelayedLiftKit.lean).
The [worked example](../../lean/Examples/DelayedLiftKitDemo.lean) uses `delayedSectionDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-moving-cut-serre-image-comparison`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/DelayedLiftKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
