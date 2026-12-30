# CompactGraphExtensionKit

Extend a homomorphism uniquely along a dense homomorphism by closing its graph.

Require the image in the target to lie in a compact set and control images of small elements at the identity. The dense map may have a kernel.

## Usage

Import `GoldbachCircleToolkit.CompactGraphExtensionKit` and open `GoldbachCircleToolkit.CompactGraphExtension`.
The [module](../../lean/GoldbachCircleToolkit/CompactGraphExtensionKit.lean) provides `isClosedMap_fst_on`, `existsUnique_extension`, `existsUnique_extension_of_finite_range`.
See the [worked example](../../lean/Examples/CompactGraphExtensionKitDemo.lean) for `finiteQuotientDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/CompactGraphExtensionKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
