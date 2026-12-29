# TriangularSamplingKit

Original Lean formalization and example by @dhw1225, contributed under Apache-2.0. Written with OpenAI GPT-6 in Codex. The module uses Mathlib’s `Finset.Nat.antidiagonalTuple 3 n` for the triangular grid. Its coordinate-sum description follows from `Finset.Nat.mem_antidiagonalTuple` and `Fin.sum_univ_three`.

## Result

Choose a coordinate and its value uniformly on the grid of integer triples with nonnegative entries summing to `n`. Try a uniform point on that slice. After a failure, draw again on the same slice, mixing its uniform law with uniform draws near either endpoint. The draws are independent conditional on the slice.

If the first success probability is `m = firstMean n f`, the two-trial probability `twoTrialSuccess n f` is at least `m + m * (1 - m)^2 / 64`. This holds even for the one-point grid. A fixed direction attains at least this bound when averaged over the slice value. The proof controls failures on a square of low coordinate values and uses the endpoint draws to cover points with a large remaining coordinate.

The example applies the estimate to a target whose first-trial mass is at least one half. It bounds the target size below by `(n + 1)^2 / 8` and proves that one direction has success probability at least `257 / 512`.
