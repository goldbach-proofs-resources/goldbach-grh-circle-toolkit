# ConormalKit

Obtain a principal relation ideal from a common conormal line over an algebraically closed field.

The tuple must be algebraically dependent. All evaluated gradients lie on the specified line and the irreducible generator has nonzero gradient.

## Usage

Import `GoldbachCircleToolkit.ConormalKit` and open `GoldbachCircleToolkit.ConormalLine`.
The [module](../../lean/GoldbachCircleToolkit/ConormalKit.lean) provides `conormal`.
See the [worked example](../../lean/Examples/ConormalKitDemo.lean) for `transverseDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/ConormalKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
