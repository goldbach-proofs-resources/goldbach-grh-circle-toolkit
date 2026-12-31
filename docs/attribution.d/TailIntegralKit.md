# TailIntegralKit

Regularize locally constant functions with multiplicative tails by subtracting a dilated copy.

Over a nonarchimedean local field the tail condition holds outside a compact set. The chosen dilation must make the normalizing denominator nonzero. This gives agreement on compact supports and independence of admissible scale.

## Usage

Import `GoldbachCircleToolkit.TailIntegralKit` and open `GoldbachCircleToolkit.TailIntegral`.
The [module](../../lean/GoldbachCircleToolkit/TailIntegralKit.lean) provides `HasTail`, `regularized`, `regularized_compact`, `regularized_scale`, `regularized_shift`, `regularized_independent`.
See the [worked example](../../lean/Examples/TailIntegralKitDemo.lean) for `constantBackgroundDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/TailIntegralKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
