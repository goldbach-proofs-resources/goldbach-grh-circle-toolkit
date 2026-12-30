# AlternatingOrbitKit

Construct integer weights cancelling invariant functions for a finite family of commuting involutions.

Pairing uses additive inverses. To recover a value require the stated isolation condition for nonempty products of the involutions.

## Usage

Import `GoldbachCircleToolkit.AlternatingOrbitKit` and open `GoldbachCircleToolkit.AlternatingOrbit`.
The [module](../../lean/GoldbachCircleToolkit/AlternatingOrbitKit.lean) provides `difference_pairing`, `exists_weights`.
See the [worked example](../../lean/Examples/AlternatingOrbitKitDemo.lean) for `booleanCancellationDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/AlternatingOrbitKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
