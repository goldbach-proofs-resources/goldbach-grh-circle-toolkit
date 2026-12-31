# SocleLayersKit

Characterize stable subspaces admitting a prescribed number of semisimple layers.

The iterated socle minimizes the quotient dimension. Zero layers are allowed, so the criterion uses containment.

## Usage

Import `GoldbachCircleToolkit.SocleLayersKit` and open `GoldbachCircleToolkit.SocleLayers`.
The [module](../../lean/GoldbachCircleToolkit/SocleLayersKit.lean) provides `Stable`, `Soc`, `Layer`, `Short`, `next_layer`, `advance`, `restrict_layer`, `classify`.
See the [worked example](../../lean/Examples/SocleLayersKitDemo.lean) for `shortSupDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/SocleLayersKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
