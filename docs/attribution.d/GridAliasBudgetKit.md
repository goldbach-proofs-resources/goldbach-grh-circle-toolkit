# GridAliasBudgetKit

For each row i choose a positive grid size vᵢ, a primitive complex root of that order, a nonnegative weight and a row-dependent frequency multiplier. In `weighted_grid_bound` charge a frequency h only to rows with vᵢ dividing h. Repeated sizes count separately. `uniform_grid_bound` splits off the constant coefficient, which survives every grid.

The character average is classical. The contribution is a weighted interface from full grids to per-frequency incidence bounds. The caller supplies those bounds. Arbitrary incomplete grids require a separate estimate. `twoGridsDemo` uses frequencies −2, 0 and 3 and two grid sizes, 2 and 3.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
