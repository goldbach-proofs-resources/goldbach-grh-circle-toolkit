# ProductMatrixKit

Compose finite coordinatewise matrix products and compute Gram matrices after reindexing.

The product law works over a commutative semiring. The bijectivity criterion uses square matrices over a commutative ring. Gram matrices use ordinary transpose.

## Usage

Import `GoldbachCircleToolkit.ProductMatrixKit` and open `GoldbachCircleToolkit.ProductMatrix`.
The [module](../../lean/GoldbachCircleToolkit/ProductMatrixKit.lean) provides `product`, `product_mul`, `surjective_mulVec`, `bijective_mulVec`, `reindexed_gram`.
See the [worked example](../../lean/Examples/ProductMatrixKitDemo.lean) for `walshGramDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/ProductMatrixKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
