import GoldbachCircleToolkit.FrobeniusNumberKit

open scoped Classical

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

/-- For `3` and `4`, Sylvester's count: `(3 - 1) * (4 - 1) / 2 = 3` positive integers are not
representable. -/
theorem three_four_count :
    ((Finset.Icc 1 (3 * 4 - 3 - 4)).filter (fun n => ¬ ∃ x y : ℕ, 3 * x + 4 * y = n)).card
      = (3 - 1) * (4 - 1) / 2 :=
  card_not_representable (a := 3) (b := 4) (by decide) (by decide) (by decide)

/-- For `3` and `4`, exactly one of `n` and its complement is representable. -/
theorem three_four_complement (n : ℕ) (hn : n ≤ 3 * 4 - 3 - 4) :
    (∃ x y : ℕ, 3 * x + 4 * y = n) ↔
      ¬ ∃ x y : ℕ, 3 * x + 4 * y = 3 * 4 - 3 - 4 - n :=
  representable_iff_not_complement (a := 3) (b := 4) (by decide) (by decide) (by decide) hn

end GoldbachCircleToolkitExamples.FrobeniusNumber
