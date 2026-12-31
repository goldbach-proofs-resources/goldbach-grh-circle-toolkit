# SpectralWeightsKit

Prescribe scalar actions on generalized eigenspaces and transport them across compatible bilinear maps.

For the operator construction use a split characteristic polynomial and finite dimension. Bilinear compatibility is proved at the level of generalized eigenspaces.

## Usage

Import `GoldbachCircleToolkit.SpectralWeightsKit` and open `GoldbachCircleToolkit.SpectralWeights`.
The [module](../../lean/GoldbachCircleToolkit/SpectralWeightsKit.lean) provides `iSup_eq_top_of_split`, `generalized_induction`, `existsUnique_weight`, `map_bilinear`.
See the [worked example](../../lean/Examples/SpectralWeightsKitDemo.lean) for `multiplicativeSemisimplePartDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/SpectralWeightsKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
