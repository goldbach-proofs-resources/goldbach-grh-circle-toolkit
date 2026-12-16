# QuaternionBlockKit

ftxj contributed the [Lean module](../../lean/GoldbachCircleToolkit/QuaternionBlockKit.lean) and [examples](../../lean/Examples/QuaternionBlockKitDemo.lean) under Apache-2.0. These are original proofs using Mathlib. OpenAI GPT-6 assisted through Codex. No human proof review is claimed.

Use scalar-first Hamilton coordinates. For two sets of rows X and Z, multiply each conjugated X row by its paired Z row. The real coordinate of this product is their ordinary inner product. The squared length of the sum of these products expands into ordered pairs. The identity `same_side` evaluates each term by correlating two X rows and two Z rows separately.

The theorem `masked_bound` replaces any chosen subset of these terms by an upper bound using the row energies. The relation may contain the diagonal and need not be symmetric. The factor four comes from bounding twice a product of lengths by the sum of squared lengths at each endpoint. For a rectangular block, `rectangle_bound` factors the cost into the product of two energy totals. The examples use an arbitrary grouping of the rows and show equality in the one-pair bound for identical data.
