import Mathlib
import GoldbachCircleToolkit.PerfectNumberKit

/-!
End-to-end demos for `PerfectNumberKit`: the `EulerForm` witness bundle is inhabited at a
concrete number, the odd-divisor-sum square lemma is instantiated numerically, and the
`isPerfect` predicate is evaluated on `6`, `28` and `1` through the `Nat.Perfect` bridge.
-/

namespace GoldbachCircleToolkitExamples.PerfectNumberKit

open GoldbachCircleToolkit.PerfectNumberKit

/-- `EulerForm` is inhabited at `45 = 5 ^ 1 * 3 ^ 2`: the bundle records the Euler-form
shape only, not the (false for `45`) perfectness of the number. -/
theorem eulerForm_45 : Nonempty (EulerForm 45) :=
  ⟨⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- `sumDivisors 9 = σ(3 ^ 2) = 1 + 3 + 9 = 13`. -/
private lemma sumDivisors_nine : GoldbachCircleToolkit.SigmaKit.sumDivisors 9 = 13 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
    GoldbachCircleToolkit.SigmaKit.sumDivisors_prime_pow (by norm_num : (3 : ℕ).Prime)]
  norm_num

/-- The odd-divisor-sum square lemma at `m = 9`: `9` is odd and `σ(9) = 13` is odd, so `9`
is a square. -/
theorem isSquare_of_sumDivisors_odd_demo : IsSquare 9 :=
  isSquare_of_sumDivisors_odd (by norm_num) (by rw [sumDivisors_nine]; norm_num)

/-- `6` and `28` are perfect numbers, while `1` is not: the predicate is evaluated on
concrete numbers through `isPerfect_iff_nat_perfect`. -/
theorem perfectNumberKitDemo : isPerfect 6 ∧ isPerfect 28 ∧ ¬ isPerfect 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isPerfect_iff_nat_perfect]
    decide
  · rw [isPerfect_iff_nat_perfect]
    decide
  · exact fun h1 => isPerfect_ne_one h1 rfl

/-- The positivity half of `isPerfect`, instantiated at `6`. -/
theorem isPerfect_ne_zero_demo : (6 : ℕ) ≠ 0 :=
  isPerfect_ne_zero (n := 6) perfectNumberKitDemo.1

end GoldbachCircleToolkitExamples.PerfectNumberKit
