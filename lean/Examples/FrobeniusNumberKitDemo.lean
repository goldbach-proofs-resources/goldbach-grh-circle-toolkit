import GoldbachCircleToolkit.FrobeniusNumberKit

/-!
End-to-end demo for `FrobeniusNumberKit`: the coins `2` and `3` instance, a concrete
non-representable number and the representability of everything larger.
-/

namespace GoldbachCircleToolkitExamples.FrobeniusNumber

open GoldbachCircleToolkit.FrobeniusNumberKit

/-- For coins `2` and `3` the greatest non-representable number is `2 * 3 - 2 - 3 = 1`. -/
theorem frobenius_two_three :
    IsGreatest {n : ℕ | ¬ ∃ x y : ℕ, 2 * x + 3 * y = n} 1 :=
  frobenius_number (by decide) (by decide) (by decide)

/-- `1` is not of the form `2 * x + 3 * y`. -/
theorem one_not_representable : ¬ ∃ x y : ℕ, 2 * x + 3 * y = 1 :=
  frobenius_not_representable (by decide) (by decide) (by decide)

/-- Every `n > 1` is of the form `2 * x + 3 * y`. -/
theorem gt_one_representable (n : ℕ) (hn : 1 < n) : ∃ x y : ℕ, 2 * x + 3 * y = n :=
  frobenius_representable_of_gt (by decide) (by decide) (by decide) (by simpa using hn)

end GoldbachCircleToolkitExamples.FrobeniusNumber
