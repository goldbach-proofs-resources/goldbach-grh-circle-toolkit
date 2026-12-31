# ExactTraceKit

Split a trace at the middle of an exact pair of intertwining maps and evaluate weighted diagonal traces.

Only exactness at the middle is needed. Restricted traces on the two images avoid choosing splittings.

## Usage

Import `GoldbachCircleToolkit.ExactTraceKit` and open `GoldbachCircleToolkit.ExactTrace`.
The [module](../../lean/GoldbachCircleToolkit/ExactTraceKit.lean) provides `mid`, `diagonal`.
See the [worked example](../../lean/Examples/ExactTraceKitDemo.lean) for `traceSixDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/ExactTraceKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
