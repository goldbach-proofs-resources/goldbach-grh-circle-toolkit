import GoldbachCircleToolkit.CoprimeExponentialSumKit

/-!
# End-to-end demo for `CoprimeExponentialSumKit`

The kit is read on small moduli.

* The Ramanujan sum of modulus `15` at a coprime frequency is `μ 15 = 1`, since `15` is the
  product of two distinct primes; at a prime modulus it is `-1`.
* One period of a coprime phase of order `5` adds up to `0`.
* The multiples of `3` below `15` are `0, 3, 6, 9, 12`, and those of `15` are just `0`.
-/

namespace GoldbachCircleToolkit.CoprimeExponentialSumDemo

open Finset ArithmeticFunction

/-- `μ 15 = 1`: `15` is the product of two distinct primes. -/
theorem coprimeExponentialSumDemo_moebius_fifteen :
    ((ArithmeticFunction.moebius 15 : ℤ) : ℂ) = 1 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := 3) (n := 5) (by norm_num),
    ArithmeticFunction.moebius_apply_prime (p := 3) (by norm_num),
    ArithmeticFunction.moebius_apply_prime (p := 5) (by norm_num)]
  norm_num

/-- The Ramanujan sum of modulus `15` at a coprime frequency is `1`. -/
theorem coprimeExponentialSumDemo_ramanujan_fifteen (a : ℕ) (ha : Nat.Coprime a 15) :
    (∑ b ∈ (Finset.range 15).filter (fun b => Nat.Coprime b 15),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / 15 : ℝ) * Complex.I)) = 1 := by
  have h := GoldbachCircleToolkit.CoprimeExponentialSum.ramanujan_sum_coprime_eq_moebius
    15 (by norm_num) a ha
  simp only [Nat.cast_ofNat] at h
  rw [h, coprimeExponentialSumDemo_moebius_fifteen]

/-- At the prime `7`, the Ramanujan sum at a coprime frequency is `-1`. -/
theorem coprimeExponentialSumDemo_ramanujan_prime (a : ℕ) (ha : Nat.Coprime a 7) :
    (∑ b ∈ (Finset.range 7).filter (fun b => Nat.Coprime b 7),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / 7 : ℝ) * Complex.I)) = -1 := by
  have h := GoldbachCircleToolkit.CoprimeExponentialSum.ramanujan_sum_prime_eq_neg_one
    (p := 7) (by norm_num) a ha
  simp only [Nat.cast_ofNat] at h
  rw [h]

/-- One period of the phase `exp (2πi · 2 k / 5)` adds up to `0`. -/
theorem coprimeExponentialSumDemo_geom :
    (∑ k ∈ Finset.range 5, Complex.exp ((2 * Real.pi * (2 : ℝ) * k / 5 : ℝ) * Complex.I)) = 0 := by
  have h := GoldbachCircleToolkit.CoprimeExponentialSum.geom_sum_coprime_eq_ite
    5 (by norm_num) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- The multiples of `3` below `15` are `0, 3, 6, 9, 12`. -/
theorem coprimeExponentialSumDemo_multiples :
    (Finset.range 15).filter (fun b => 3 ∣ b) = {0, 3, 6, 9, 12} := by
  rw [GoldbachCircleToolkit.CoprimeExponentialSum.range_filter_dvd_eq_image_range_mul 15 3
    (by decide)]
  decide

/-- The only multiple of `15` below `15` is `0`, so the divisor slice at `d = 15` is the
whole geometric sum. -/
theorem coprimeExponentialSumDemo_divisor_slice (a : ℕ) (ha : Nat.Coprime a 15) :
    (∑ b ∈ (Finset.range 15).filter (fun b => 15 ∣ b),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / 15 : ℝ) * Complex.I)) = 1 := by
  have h := GoldbachCircleToolkit.CoprimeExponentialSum.divisor_slice_eq_ite
    15 15 (by norm_num) (by decide) a ha
  simp only [Nat.cast_ofNat] at h
  rw [h]
  norm_num

end GoldbachCircleToolkit.CoprimeExponentialSumDemo
