# SplitKernelProductKit

Test a pair of homomorphisms for bijectivity by restricting the second to the kernel of the first.

Take the image as the first codomain. The second homomorphism must be defined on the whole group to obtain the product equivalence and unique lifts.

## Usage

Import `GoldbachCircleToolkit.SplitKernelProductKit` and open `GoldbachCircleToolkit.SplitKernelProduct`.
The [module](../../lean/GoldbachCircleToolkit/SplitKernelProductKit.lean) provides `bijective_pair_iff`, `splitEquiv`, `unique_lift`.
See the [worked example](../../lean/Examples/SplitKernelProductKitDemo.lean) for `twistedLiftDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/SplitKernelProductKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
