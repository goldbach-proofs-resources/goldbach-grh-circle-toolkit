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

private theorem crossing_squarefree : Squarefree ((3*5)*(7*31) : ℕ) := by
  rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
  exact ⟨by decide,
    ⟨by decide, (by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 5).squarefree⟩,
    ⟨by decide, (by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 31).squarefree⟩⟩

/-- A nonzero whole tail after cancellation between distinct surviving blocks. -/
theorem crossing_tail_example : logTail 35 3255 = Real.log 105 - Real.log 31 := by
  exact logTail_four_primes_crossing 35 3 5 7 31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) crossing_squarefree
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem crossing_mass_example :
    profileMass 35 3 5 (7*31) = Real.log 105 + Real.log 31 := by
  exact profileMass_four_primes_crossing 35 3 5 7 31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) crossing_squarefree
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The cancellation band is compatible with a cutoff below the square root. -/
theorem crossing_strict_improvement_example :
    (35 : ℕ)^2 < 3255 ∧
      |logTail 35 3255| < profileMass 35 3 5 (7*31) := by
  refine ⟨by norm_num, ?_⟩
  rw [crossing_tail_example, crossing_mass_example]
  have hle : Real.log 31 ≤ Real.log 105 := Real.log_le_log (by norm_num) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hpos : 0 < Real.log 31 := Real.log_pos (by norm_num)
  linarith

theorem crossing_squared_deficit_example :
    (logTail 35 3255)^2 + 4*Real.log 105*Real.log 31 =
      (profileMass 35 3 5 (7*31))^2 := by
  exact logTail_sq_add_four_primes_deficit 35 3 5 7 31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) crossing_squarefree
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem lifted_squarefree : Squarefree (((23*29)*(31*887))*3 : ℕ) := by
  rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff,
    Nat.squarefree_mul_iff]
  exact ⟨by decide,
    ⟨by decide,
      ⟨by decide, (by norm_num : Nat.Prime 23).squarefree,
        (by norm_num : Nat.Prime 29).squarefree⟩,
      ⟨by decide, (by norm_num : Nat.Prime 31).squarefree,
        (by norm_num : Nat.Prime 887).squarefree⟩⟩,
    (by norm_num : Nat.Prime 3).squarefree⟩

theorem lifted_tail_example : logTail 2697 55021497 = 0 := by
  exact logTail_lifted_crossing_zero 2697 23 29 31 887 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) lifted_squarefree
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem lifted_region_example : liftedCrossingRegion 2697 55021497 := by
  refine ⟨23, 29, 31, 887, 3, ?_⟩
  norm_num

theorem lifted_example_below_power : (2697 : ℕ)^9 < 55021497^4 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every composite-factor decomposition still has an incomplete divisor block. -/
theorem lifted_example_has_boundary (c : ℕ)
    (hc : c ∈ (55021497 : ℕ).divisors) (hc1 : 1 < c) (hcnp : ¬c.Prime) :
    ∃ b ∈ (55021497/c).divisors, b ≤ 2697 ∧ 2697 < c*b := by
  have hd : (55021497 : ℕ).divisors = {1, 3, 23, 29, 31, 69, 87, 93, 667, 713, 887, 899, 2001, 2139, 2661, 2697, 20401, 20677, 25723, 27497, 61203, 62031, 77169, 82491, 591629, 632431, 797413, 1774887, 1897293, 2392239, 18340499, 55021497} := by
    change ((((23*29)*(31*887))*3 : ℕ).divisors) = _
    rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
      (by norm_num : Nat.Prime 23).divisors, (by norm_num : Nat.Prime 29).divisors,
      (by norm_num : Nat.Prime 31).divisors, (by norm_num : Nat.Prime 887).divisors,
      (by norm_num : Nat.Prime 3).divisors]
    decide
  rw [hd] at hc
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hc1
  · exact (hcnp (by norm_num)).elim
  · exact (hcnp (by norm_num)).elim
  · exact (hcnp (by norm_num)).elim
  · exact (hcnp (by norm_num)).elim
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact (hcnp (by norm_num)).elim
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num [Nat.mem_divisors], by norm_num, by norm_num⟩

end GoldbachCircleToolkit.MobiusPrimePairBlockDemo
