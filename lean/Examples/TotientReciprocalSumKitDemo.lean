import GoldbachCircleToolkit.TotientReciprocalSumKit

/-!
# End-to-end demo for `TotientReciprocalSumKit`

Over the small moduli.  A reduced residue system below `10` is decided by the kernel, Gauss's
inequality is checked at `12`, and the reciprocal-totient bound is turned into a number with
`log 10 ≤ 9`.
-/

namespace GoldbachCircleToolkit.TotientReciprocalSumDemo

open Finset TotientReciprocalSum

/-- A reduced residue system below `10`, decided by the kernel. -/
theorem totientReciprocalSumDemo_unitsBelow_list : unitsBelow 10 = {1, 3, 7, 9} := by
  decide

/-- …and there are `φ 10 = 4` of them. -/
theorem totientReciprocalSumDemo_unitsBelow_card : (unitsBelow 10).card = 4 := by
  rw [unitsBelow_card]
  decide

/-- Gauss at `12`: `d (12) = 6` and `φ (12) = 4`. -/
theorem totientReciprocalSumDemo_gauss : 12 ≤ (12 : ℕ).divisors.card * Nat.totient 12 := by
  norm_num [le_divisorCount_mul_totient 12 (by norm_num)]

/-- The reciprocal-totient sum over the moduli up to `10` is at most `(1 + log 10) ^ 2` … -/
theorem totientReciprocalSumDemo_sum : (∑ q ∈ Icc 1 10, 1 / (Nat.totient q : ℝ)) ≤ (1 + Real.log 10) ^ 2 :=
  sum_inv_totient_le 10

/-- … which is at most `100`, since `log 10 ≤ 9`. -/
theorem totientReciprocalSumDemo_sum_le : (∑ q ∈ Icc 1 10, 1 / (Nat.totient q : ℝ)) ≤ 100 := by
  refine (sum_inv_totient_le 10).trans ?_
  have h : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  calc
    (1 + Real.log 10) ^ 2 ≤ (1 + 9) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 100 := by norm_num

/-- The bound holds for any selection of moduli below `Q`. -/
theorem totientReciprocalSumDemo_subset (s : Finset ℕ) (hs : s ⊆ Icc 1 100) :
    (∑ q ∈ s, 1 / (Nat.totient q : ℝ)) ≤ (1 + Real.log 100) ^ 2 :=
  sum_inv_totient_le_of_subset 100 hs

end GoldbachCircleToolkit.TotientReciprocalSumDemo
