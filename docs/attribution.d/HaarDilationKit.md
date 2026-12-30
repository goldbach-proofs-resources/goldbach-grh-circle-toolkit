# HaarDilationKit

Extend the distributive Haar character by zero and change variables in vector-valued integrals.

Use this for changes of variables in local zeta integrals. For volume ratios use Mathlib’s `MeasureTheory.distribHaarChar_eq_div` on a set of positive finite measure. The integral uses the reciprocal multiplier.

## Usage

Import `GoldbachCircleToolkit.HaarDilationKit` and open `GoldbachCircleToolkit.HaarDilation`.
The [module](../../lean/GoldbachCircleToolkit/HaarDilationKit.lean) provides `modulus`, `modulus_eq`, `character_mulLeft`, `integral_equiv`, `integral_mul_left`.
See the [worked example](../../lean/Examples/HaarDilationKitDemo.lean) for `affinePowerDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/HaarDilationKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
