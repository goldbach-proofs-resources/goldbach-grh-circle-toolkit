# HaarDilationKit

Compute volume ratios and integral change of variables for additive automorphisms and nonzero field dilations.

For a regular additive Haar measure the integral multiplier is the reciprocal volume factor. The volume comparison requires a test set of positive finite measure.

## Usage

Import `GoldbachCircleToolkit.HaarDilationKit` and open `GoldbachCircleToolkit.HaarDilation`.
The [module](../../lean/GoldbachCircleToolkit/HaarDilationKit.lean) provides `modulus`, `modulus_eq`, `volume_ratio`, `integral_equiv`, `integral_mul_left`.
See the [worked example](../../lean/Examples/HaarDilationKitDemo.lean) for `affinePowerDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/HaarDilationKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
