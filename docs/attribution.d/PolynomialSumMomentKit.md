# PolynomialSumMomentKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/PolynomialSumMomentKit.lean) and [example](../../lean/Examples/PolynomialSumMomentKitDemo.lean) under Apache-2.0 with assistance from OpenAI GPT-6 through Codex. This is an original Mathlib formalization. Human review is pending.

The basic counting fact is that a prescribed difference of two labels on the same finite set occurs at most as often as zero. For the classical version in the Vinogradov system, see [Kevin Ford, page 5, after equation (1.4)](https://arxiv.org/pdf/1910.08209#page=5). The proof here uses finite fiber counts and the inequality 2ab ≤ a² + b².

For an equality of two polynomial sums, a vector of lower power sum differences fixes the difference of the highest power sums. The leading coefficient need only be nonzero. The theorem `polynomial` counts the vectors that actually occur. To use a convenient larger set of differences, use `covered` with the determination proof from `coefficient`.

The example evaluates the quadratic 3 − 2x² at −1, 0 and 1, counts the five equal-value pairs and applies the bound. It also specializes the polynomial theorem to arbitrary finite sets of two-entry tuples.
