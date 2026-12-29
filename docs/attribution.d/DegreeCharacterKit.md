# DegreeCharacterKit

Build characters from integer degrees, control compact subgroups and eliminate finite images of divisible groups.

The degree maps must have open kernels for the topological conclusions. The finite-image test is algebraic and works for groups whose positive power maps are surjective.

## Usage

Import `GoldbachCircleToolkit.DegreeCharacterKit` and open `GoldbachCircleToolkit.DegreeCharacter`.
The [module](../../lean/GoldbachCircleToolkit/DegreeCharacterKit.lean) provides `degreeCharacter`, `isOpen_ker`, `compact_le_ker_of_torsionFree`, `compact_le_ker`, `eq_one_of_finite_range_of_surjective_pow`, `torus_eq_one_of_finite_range`.
See the [worked example](../../lean/Examples/DegreeCharacterKitDemo.lean) for `degreeTwistDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/DegreeCharacterKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
