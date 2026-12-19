import Mathlib
import GoldbachCircleToolkit.LTKit

/-!
End-to-end demos for `LTKit`: the two `padicValNat` lifting-the-exponent forms and the
three applications, instantiated at small odd primes and checked numerically.
-/

namespace GoldbachCircleToolkitExamples.LTKit

open GoldbachCircleToolkit.LTKit

/-- `v₃(3) = 1`. -/
private lemma v3_three : padicValNat 3 3 = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.Prime.multiplicity_self (hp := ⟨by decide⟩)

/-- `v₃(6) = v₃(2) + 1 = 1`. -/
private lemma v3_six : padicValNat 3 6 = 1 := by
  rw [Nat.padicValNat_def, show (6 : ℕ) = 3 * 2 by norm_num,
    multiplicity_base_mul (by norm_num : 1 < 3) (by norm_num : (2 : ℕ) ≠ 0),
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (3 : ℕ) ∣ 2)]

/-- `v₃(5⁶ - 2⁶) = v₃(3) + v₃(6) = 2`: the coprime form of subtractive LTE. -/
theorem lteDemo : padicValNat 3 (5 ^ 6 - 2 ^ 6) = 2 := by
  rw [padicValNat_pow_sub_pow_of_coprime (p := 3) (a := 5) (b := 2) (n := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [show (5 : ℕ) - 2 = 3 by norm_num, v3_three, v3_six]

/-- `v₃(7³ + 2³) = v₃(9) + v₃(3) = 2 + 1 = 3`: the additive LTE form. -/
theorem lteAddDemo : padicValNat 3 (7 ^ 3 + 2 ^ 3) = 3 := by
  have h9 : padicValNat 3 9 = 2 := by
    rw [Nat.padicValNat_def, show (9 : ℕ) = 3 ^ 2 by norm_num,
      multiplicity_base_pow (by norm_num : 1 < 3) 2]
  rw [padicValNat_pow_add_pow (p := 3) (a := 7) (b := 2) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [show (7 : ℕ) + 2 = 9 by norm_num, h9, v3_three]

/-- `v₃(10⁹ - 7⁹) = v₃(3) + v₃(3) + v₃(3) = 3`: iterated subtractive LTE. -/
theorem lteIterDemo : padicValNat 3 (10 ^ (3 * 3) - 7 ^ (3 * 3)) = 3 := by
  rw [padicValNat_pow_mul_pow_sub_pow (p := 3) (a := 10) (b := 7) (k := 3) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [show (10 : ℕ) - 7 = 3 by norm_num, v3_three]

/-- `v₃(1 + 10 + 10²) = v₃(111) = 1`: the `p`-th cyclotomic polynomial at `a = 10`. -/
theorem geomSumDemo : padicValNat 3 (∑ i ∈ Finset.range 3, (10 : ℕ) ^ i) = 1 :=
  padicValNat_geom_sum_prime (p := 3) (a := 10) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)

/-- `v₇(σ(29²)) = v₇(3) = 0`: the divisor-sum application at `q = 29`, `e = 2`. -/
theorem sigmaDemo : padicValNat 7 (∑ d ∈ (29 ^ 2).divisors, d) = 0 := by
  rw [padicValNat_sigma_prime_pow_of_dvd_sub_one (p := 7) (q := 29) (e := 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)]
  rw [Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (7 : ℕ) ∣ 2 + 1)]

end GoldbachCircleToolkitExamples.LTKit
