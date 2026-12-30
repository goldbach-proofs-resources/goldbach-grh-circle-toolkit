# PolynomialMatrixRootKit

Lift square roots modulo split polynomials and construct polynomial square roots of invertible matrices.

In characteristic different from two, require nonzero roots admitting square roots. This holds for the characteristic polynomial of an invertible matrix over an algebraically closed field. A simple zero obstructs a global perfect power.

## Usage

Import `GoldbachCircleToolkit.PolynomialMatrixRootKit` and open `GoldbachCircleToolkit.PolynomialMatrixRoot`.
The [module](../../lean/GoldbachCircleToolkit/PolynomialMatrixRootKit.lean) provides `simple_zero`, `lift_linear_factor`, `sqrt_mod`, `sqrt_of_annihilator`, `exists_polynomial_sqrt`.
See the [worked example](../../lean/Examples/PolynomialMatrixRootKitDemo.lean) for `residueRootDemo`, `commutingRootDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/PolynomialMatrixRootKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
