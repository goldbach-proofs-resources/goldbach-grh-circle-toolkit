# CocycleSectionsKit

Identify equivariant sections on a transitive orbit with stabilizer-fixed values.

Evaluate at a chosen point. The cocycle identities and stabilizer condition ensure reconstruction is independent of the chosen transporter.

## Usage

Import `GoldbachCircleToolkit.CocycleSectionsKit` and open `GoldbachCircleToolkit.CocycleSections`.
The [module](../../lean/GoldbachCircleToolkit/CocycleSectionsKit.lean) provides `equivariantSections`, `stabilizerFixed`, `evaluate_bijective`, `evaluationEquiv`, `evaluationEquiv_symm_apply`.
See the [worked example](../../lean/Examples/CocycleSectionsKitDemo.lean) for `regularActionDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/CocycleSectionsKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
