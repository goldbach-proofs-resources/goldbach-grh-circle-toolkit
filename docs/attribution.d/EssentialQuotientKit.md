# EssentialQuotientKit

Preserve a vector in every nonzero submodule of a quotient and detect nilpotent endomorphisms there.

Nilpotence uses a Noetherian module and an endomorphism killing the essential vector. Finite-dimensional thickenings use a finite type algebra over a field and an ideal with maximal radical.

## Usage

Import `GoldbachCircleToolkit.EssentialQuotientKit` and open `GoldbachCircleToolkit.EssentialQuotient`.
The [module](../../lean/GoldbachCircleToolkit/EssentialQuotientKit.lean) provides `exists_essential_image`, `nilpotent_of_kill`, `mem_radical_annihilator`, `finite_thickening`.
See the [worked example](../../lean/Examples/EssentialQuotientKitDemo.lean) for `fixedEssentialDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/EssentialQuotientKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
