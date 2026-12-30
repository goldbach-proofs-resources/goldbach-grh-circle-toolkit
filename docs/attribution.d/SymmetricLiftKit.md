# SymmetricLiftKit

Factor a symmetric array with vanishing two-by-two minors over an injective ring extension.

The coefficient ring may have zero divisors and the indices may be infinite. The factors live in the extension.

## Usage

Import `GoldbachCircleToolkit.SymmetricLiftKit` and open `GoldbachCircleToolkit.SymmetricLift`.
The [module](../../lean/GoldbachCircleToolkit/SymmetricLiftKit.lean) provides `liftRows`, `exchange`.
See the [worked example](../../lean/Examples/SymmetricLiftKitDemo.lean) for `liftThreeDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/SymmetricLiftKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
