# PairedPfaffianKit

Prove cancellation of a matching-sum Pfaffian under a transposition preserving the matrix.

The matrix is skew-symmetric over a commutative ring with an inverse of two. Canonical pair representatives remove the need to divide by a factorial.

Apply the transposition test directly to alternating matrices with repeated rows. The proof selects canonical matchings internally.

## Usage

Import `GoldbachCircleToolkit.PairedPfaffianKit` and open `GoldbachCircleToolkit.PairedPfaffian`.
The [module](../../lean/GoldbachCircleToolkit/PairedPfaffianKit.lean) provides `pf`, `canon`, `term_eq`, `swap_zero`.
See the [worked example](../../lean/Examples/PairedPfaffianKitDemo.lean) for `pfDuplicateDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/PairedPfaffianKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
