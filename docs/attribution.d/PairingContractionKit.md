# PairingContractionKit

Separate two four-index arrays using local row and column probes over a commutative semiring.

Two rectangular matrices may have an infinite shared index type. Only the outer ones need to be finite. Two scalar responses, one and zero, give an explicit linear retraction. In the invertible square case the probes come from the inverse matrix.

## Application

A rectangular example over the natural numbers recovers both coefficients from an encoding with an infinite middle index.

Import `GoldbachCircleToolkit.PairingContractionKit` and open `GoldbachCircleToolkit.PairingContraction`.
Start with [`retraction_of_local_pairings`](../../lean/GoldbachCircleToolkit/PairingContractionKit.lean).
The [worked example](../../lean/Examples/PairingContractionKitDemo.lean) uses `rectangular_encodingDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-double-killing-retract`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/PairingContractionKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
