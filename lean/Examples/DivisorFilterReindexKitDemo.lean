import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import GoldbachCircleToolkit.DivisorFilterReindexKit

/-!
End-to-end demo for `DivisorFilterReindexKit`: divisor sums of `12` filtered by the divisor `3`,
the complementary-divisor involution, the complement form and the coprime split of 6.
-/

namespace GoldbachCircleToolkitExamples.DivisorFilterReindex

open GoldbachCircleToolkit.DivisorFilterReindexKit

/-- Only the divisors of `12` that are multiples of `3` contribute. -/
theorem twelve_filter (f : ℕ → ℝ) :
    ∑ e ∈ (12 : ℕ).divisors, (if 3 ∣ e then f e else 0) = ∑ t ∈ (4 : ℕ).divisors, f (3 * t) :=
  sum_divisors_filter_dvd (by norm_num) (by norm_num) f

/-- The complementary-divisor involution on `12`. -/
theorem twelve_div (g : ℕ → ℝ) :
    ∑ t ∈ (12 : ℕ).divisors, g (12 / t) = ∑ t ∈ (12 : ℕ).divisors, g t :=
  Nat.sum_div_divisors 12 g

/-- The complement form on `12` with `l = 3`: the weight `f (12 / e)` becomes `f t` on the
divisors of `4`. -/
theorem twelve_complement (f : ℕ → ℝ) :
    ∑ e ∈ (12 : ℕ).divisors, (if 3 ∣ e then f (12 / e) else 0) =
      ∑ t ∈ (4 : ℕ).divisors, f t :=
  sum_divisors_filter_dvd_div (by norm_num) (by norm_num) f

/-- For the coprime pair `2, 3` the divisor sum of `6 = 2 * 3` factors over the divisors of `2`
and `3`. -/
theorem six_coprime (f : ℕ → ℝ) :
    ∑ d ∈ (6 : ℕ).divisors, f d
      = ∑ e ∈ (2 : ℕ).divisors, ∑ t ∈ (3 : ℕ).divisors, f (e * t) :=
  sum_divisors_mul_of_coprime (a := 2) (b := 3) (by decide) f

end GoldbachCircleToolkitExamples.DivisorFilterReindex
