/-
Copyright (c) 2026 21dora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in example for `GoldbachCircleToolkit.AbelSummationKit`.

With `a k = k` and `b k = k^2` and `n = 3`, summation by parts turns
`sum_{k<3} k * ((k+1)^2 - k^2)` into `3 * 3^2 - 0 * 0^2 - sum_{k<3} ((k+1) - k) * (k+1)^2`,
and both sides evaluate to `13`.
-/
import GoldbachCircleToolkit.AbelSummationKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.AbelSummation

theorem abelSummationDemo :
    ∑ k ∈ Finset.range 3, (k : ℤ) * (((k + 1 : ℕ) : ℤ) ^ 2 - (k : ℤ) ^ 2) = 13 := by
  rw [sum_range_mul_sub (a := fun k : ℕ => (k : ℤ)) (b := fun k : ℕ => (k : ℤ) ^ 2) (n := 3)]
  norm_num [Finset.sum_range_succ]

end GoldbachCircleToolkitExamples
