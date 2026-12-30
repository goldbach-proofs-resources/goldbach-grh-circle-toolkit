# TraceRigidityKit

Construct an intertwining equivalence between completely reducible representations with equal traces.

Use a common finite-dimensional space in characteristic zero. Equality is required on all group elements.

Use the common intertwiner to compare subrepresentations before applying trace rigidity to the full representations.

## Usage

Import `GoldbachCircleToolkit.TraceRigidityKit` and open `GoldbachCircleToolkit.TraceRigidity`.
The [module](../../lean/GoldbachCircleToolkit/TraceRigidityKit.lean) provides `stable`, `cr`, `tr`, `restrict`, `cr_sub`, `common_map`, `brauer`.
See the [worked example](../../lean/Examples/TraceRigidityKitDemo.lean) for `kernelEqDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/TraceRigidityKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
