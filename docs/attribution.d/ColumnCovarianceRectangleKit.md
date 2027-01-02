# ColumnCovarianceRectangleKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/ColumnCovarianceRectangleKit.lean) and [worked examples](../../lean/Examples/ColumnCovarianceRectangleKitDemo.lean) under Apache-2.0 with assistance from OpenAI GPT-6 through Codex. This is an original formalization of finite sum and algebraic identities. Human review is pending.

The argument uses Cauchy–Schwarz on centered column averages and the mean square inequality on row pairs. The four-corner average initially includes coincidences. For binary matrices, a union bound pays separately for equal rows and equal columns. The example with one full and one empty column attains the covariance bound.

The integer calculation recovers a shared center from four labels of the form N − qb. Nonzero coordinate differences give uniqueness. In the version with natural subtraction, the candidate center must dominate the four labels.

The main results are `refined`, `gain`, `distinctGain`, `extract`, and `center`. The module and examples use only the standard Lean axioms propext, Classical.choice and Quot.sound. There are no external axioms.
