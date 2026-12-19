import GoldbachCircleToolkit.CenteredMobiusMomentKit

/-! Examples for centered Möbius moments. -/

namespace GoldbachCircleToolkit

open Finset ArithmeticFunction CenteredMobiusMoment
open scoped ArithmeticFunction.Moebius

/-- Evaluate the correction directly in the single-divisor convention. -/
theorem CenteredMobiusMomentKitDemo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ d ∈ (p * q).divisors, (μ d : ℝ) * (Real.log ↑(p * q) - 2 * Real.log d) ^ 4)
      - 16 * (Λ ^ 4) (p * q) =
      16 * Real.log p * Real.log q * (Real.log p ^ 2 + Real.log q ^ 2) := by
  rw [← moment_apply, moment_four_sub_coprime p q hp.one_lt hq.one_lt
    ((Nat.coprime_primes hp hq).mpr hne), vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hq]

/-- Repeated factors are allowed on both sides. -/
theorem centeredMoment_four_nine :
    16 * (Λ ^ 4) 36 < moment 4 36 := by
  apply (moment_four_strict_iff 4 9 (by decide) (by decide) (by decide)).mpr
  exact ⟨(isPrimePow_pow_iff (n := 2) (k := 2) (by decide)).mpr Nat.prime_two.prime.isPrimePow,
    (isPrimePow_pow_iff (n := 3) (k := 2) (by decide)).mpr Nat.prime_three.prime.isPrimePow⟩

/-- A divisor-sum lower bound without any support condition. -/
theorem centeredMoment_divisor_bound (k n : ℕ) :
    (2 : ℝ) ^ k * (Λ ^ k) n ≤
      ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log n - 2 * Real.log d) ^ k := by
  rw [← moment_apply]
  exact pow_vonMangoldt_le_moment k n

/-- The fifth moment involves only indices zero, two and four. -/
theorem centeredMoment_fifth (n : ℕ) :
    moment 5 n = 2 * ((moment 4 * Λ) n + 6 * (moment 2 * logMangoldt 2) n +
      logMangoldt 4 n) := by
  have h : (range (4 + 1)).filter Even = {0, 2, 4} := by decide
  rw [moment_succ 4, h, sum_insert (by decide : 0 ∉ ({2, 4} : Finset ℕ)),
    sum_insert (by decide : 2 ∉ ({4} : Finset ℕ)), sum_singleton, Nat.choose_zero_right,
    Nat.choose_self, show Nat.choose 4 2 = 6 by decide, Nat.sub_zero, Nat.sub_self,
    show 4 - 2 = (2 : ℕ) by decide, logMangoldt_zero, moment_zero, one_mul]
  push_cast
  ring

end GoldbachCircleToolkit
