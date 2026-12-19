import GoldbachCircleToolkit.DigitSumKit

/-!
End-to-end demo for `DigitSumKit`: concrete digit sums in bases 2 and 10, the congruence
modulo `b - 1`, trailing zeros, and the bound by the number itself.
-/

namespace GoldbachCircleToolkitExamples.DigitSum

open GoldbachCircleToolkit.DigitSumKit

/-- $1234 = 1 + 2 + 3 + 4$ in base $10$. -/
theorem digitSum_base10 : digitSum 10 1234 = 10 := by decide

/-- $255$ has eight ones in binary. -/
theorem digitSum_base2 : digitSum 2 255 = 8 := by decide

/-- Trailing zeros do not change the digit sum: $5 \cdot 10^3 = 5000$ has digit sum $5$. -/
theorem digitSum_trailing_zeros : digitSum 10 (10 ^ 3 * 5) = 5 := by decide

/-- The digit sum is congruent to the number modulo $b - 1$. -/
theorem digitSum_mod_nine : digitSum 10 1234 ≡ 1234 [MOD 9] :=
  digitSum_modEq (by decide) 1234

/-- The digit sum never exceeds the number. -/
theorem digitSum_le_1234 : digitSum 10 1234 ≤ 1234 :=
  digitSum_le (by decide) 1234

/-- The digit sum is one exactly at the powers of the base: `100 = 10^2`. -/
theorem digitSum_one_pow : digitSum 10 100 = 1 :=
  digitSum_pow 10 2 (by decide)

/-- `digitSum 10 = 1` characterises the powers of ten. -/
theorem digitSum_eq_one_iff_ten {n : ℕ} : digitSum 10 n = 1 ↔ ∃ k : ℕ, n = 10 ^ k :=
  digitSum_eq_one_iff (by decide)

/-- Adding one increases the digit sum by at most one: `99 + 1 = 100`. -/
theorem digitSum_succ_example : digitSum 10 (99 + 1) ≤ digitSum 10 99 + 1 :=
  digitSum_succ_le (by decide) 99

/-- The digit sum is subadditive. -/
theorem digitSum_add_example :
    digitSum 10 (1234 + 5678) ≤ digitSum 10 1234 + digitSum 10 5678 :=
  digitSum_add_le (by decide) 1234 5678

/-- The digit sum is submultiplicative: `12 * 34 = 408` has digit sum `12` ≤ `3 * 7`. -/
theorem digitSum_mul_example :
    digitSum 10 (12 * 34) ≤ digitSum 10 12 * digitSum 10 34 :=
  digitSum_mul_le (by decide) 12 34

end GoldbachCircleToolkitExamples.DigitSum
