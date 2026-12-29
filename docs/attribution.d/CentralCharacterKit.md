# CentralCharacterKit

Construct a central character on a simple module under a strict rank bound and detect a nonzero specialization.

The field is algebraically closed and module rank is strictly less than its cardinality. Specialization separately uses a nonzero Noetherian module.

## Usage

Import `GoldbachCircleToolkit.CentralCharacterKit` and open `GoldbachCircleToolkit.CentralCharacter`.
The [module](../../lean/GoldbachCircleToolkit/CentralCharacterKit.lean) provides `scalar_surjective`, `scalar_center`, `exists_character`, `nonzero_specialization`.
See the [worked example](../../lean/Examples/CentralCharacterKitDemo.lean) for `parameterPairDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/CentralCharacterKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
