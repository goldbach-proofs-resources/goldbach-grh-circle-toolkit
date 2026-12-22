import GoldbachCircleToolkit.MobiusPrimePairBlockKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.MobiusDivisorBlock
open GoldbachCircleToolkit.MobiusPrimePairBlock

namespace GoldbachCircleToolkit.MobiusPrimePairBlockDemo

/-- All endpoint cases for one block with factors 3, 5 and cofactor 7. -/
theorem cutoff_endpoints :
    partialBlock 0 15 7 1 = 0 ∧
    partialBlock 1 15 7 1 = Real.log 105 ∧
    partialBlock 3 15 7 1 = Real.log 3 ∧
    partialBlock 5 15 7 1 = -Real.log 7 ∧
    partialBlock 15 15 7 1 = 0 := by
  have h (Z : ℕ) := partialBlock_eq_profile Z 3 5 7 1
    (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by decide) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [profile] using h 0
  · simpa [profile] using h 1
  · simpa [profile] using h 3
  · simpa [profile] using h 5
  · simpa [profile] using h 15

/-- The complete tail, including every divisor of the cofactor. -/
theorem full_tail_example : logTail 3 105 = -Real.log 3 := by
  have hsf : Squarefree ((3*5)*7 : ℕ) := by
    rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    exact ⟨by decide, ⟨by decide, (by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 5).squarefree⟩, (by norm_num : Nat.Prime 7).squarefree⟩
  have hh := logTail_eq_neg_sum_profile 3 3 5 7 (by norm_num) (by norm_num)
    (by norm_num) hsf
  have hd : (7 : ℕ).divisors = {1, 7} := by decide
  norm_num [hd, profile] at hh
  exact hh

theorem full_profile_mass_example : profileMass 3 3 5 7 = Real.log 3 := by
  have hd : (7 : ℕ).divisors = {1, 7} := by decide
  norm_num [profileMass, hd, profileWeight]

/-- The middle region strictly improves the prior two-divisor majorant. -/
theorem strict_middle_improvement :
    profileWeight 3 3 5 7 1 < (smallerSide 3 15 1 : ℝ) * Real.log 105 := by
  have hside : smallerSide 3 15 1 = 2 := by decide
  have hlog : Real.log 3 < Real.log 105 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log 105 := Real.log_pos (by norm_num)
  norm_num [profileWeight, hside]
  linarith

/-- The upper block can vanish while it still crosses the cutoff. -/
theorem upper_boundary_zero :
    7 ∈ boundary 35 15 7 ∧ partialBlock 35 15 7 7 = 0 := by
  constructor
  · decide
  · have hh := partialBlock_eq_profile 35 3 5 7 7
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
    simpa [profile] using hh

end GoldbachCircleToolkit.MobiusPrimePairBlockDemo
