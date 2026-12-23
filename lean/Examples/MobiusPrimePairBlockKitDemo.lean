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

private theorem lifted_divisors : (55021497 : ℕ).divisors =
    {1, 3, 23, 29, 31, 69, 87, 93, 667, 713, 887, 899, 2001, 2139, 2661, 2697,
      20401, 20677, 25723, 27497, 61203, 62031, 77169, 82491, 591629, 632431,
      797413, 1774887, 1897293, 2392239, 18340499, 55021497} := by
  change ((((23*29)*(31*887))*3 : ℕ).divisors) = _
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    (by norm_num : Nat.Prime 23).divisors, (by norm_num : Nat.Prime 29).divisors,
    (by norm_num : Nat.Prime 31).divisors, (by norm_num : Nat.Prime 887).divisors,
    (by norm_num : Nat.Prime 3).divisors]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every composite-factor decomposition still has an incomplete divisor block. -/
theorem lifted_example_has_boundary (c : ℕ)
    (hc : c ∈ (55021497 : ℕ).divisors) (hc1 : 1 < c) (hcnp : ¬c.Prime) :
    ∃ b ∈ (55021497/c).divisors, b ≤ 2697 ∧ 2697 < c*b := by
  have hd := lifted_divisors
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

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem local_block_one_zero : partialBlock 2697 55021497 2 1 = 0 := by
  exact partialBlock_zero_on_lifted_crossing_region 2697 55021497 2 1
    lifted_squarefree (by norm_num) (by decide) (by norm_num)
    (by simpa using GoldbachCircleToolkit.MobiusPrimePairBlockDemo.lifted_region_example)

theorem local_block_two : partialBlock 2697 55021497 2 2 = -3*Real.log 887 := by
  rw [partialBlock_factor 2697 55021497 2 2 (by decide) (by norm_num)]
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  have h23 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 23)
  have h29 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 29)
  have h31 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 31)
  have h887 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 887)
  have hpair (a b : ℕ) (ha : ArithmeticFunction.moebius a = -1)
      (hb : ArithmeticFunction.moebius b = -1) (hab : a.Coprime b) :
      ArithmeticFunction.moebius (a*b) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, ha, hb]
    norm_num
  have h69 := hpair 3 23 h3 h23 (by decide)
  have h87 := hpair 3 29 h3 h29 (by decide)
  have h93 := hpair 3 31 h3 h31 (by decide)
  have h667 := hpair 23 29 h23 h29 (by decide)
  have h713 := hpair 23 31 h23 h31 (by decide)
  have h899 := hpair 29 31 h29 h31 (by decide)
  norm_num at h69 h87 h93 h667 h713 h899
  norm_num [lifted_divisors, h2, h3, h23, h29, h31, h69, h87, h93, h667, h713, h887, h899]
  rw [show (55021497:ℝ)=3*23*29*31*887 by norm_num,
    show (18340499:ℝ)=23*29*31*887 by norm_num,
    show (2392239:ℝ)=3*29*31*887 by norm_num,
    show (1897293:ℝ)=3*23*31*887 by norm_num,
    show (1774887:ℝ)=3*23*29*887 by norm_num,
    show (797413:ℝ)=29*31*887 by norm_num,
    show (632431:ℝ)=23*31*887 by norm_num,
    show (591629:ℝ)=23*29*887 by norm_num,
    show (82491:ℝ)=3*31*887 by norm_num,
    show (77169:ℝ)=3*29*887 by norm_num,
    show (62031:ℝ)=3*23*29*31 by norm_num,
    show (61203:ℝ)=3*23*887 by norm_num]
  repeat' rw [Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem old_boundary : boundary 2697 55021497 2 = {1,2} := by decide

theorem new_boundary : crossingBoundary 2697 55021497 2 = {2} := by
  ext b
  simp only [crossingBoundary, mem_filter, old_boundary, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1 | h2, hnot⟩
    · subst b
      exact (hnot (by simpa using
        GoldbachCircleToolkit.MobiusPrimePairBlockDemo.lifted_region_example)).elim
    · exact h2
  · intro hb
    subst b
    refine ⟨Or.inr rfl, ?_⟩
    intro hc
    have hh := partialBlock_zero_on_lifted_crossing_region 2697 55021497 2 2
      lifted_squarefree (by norm_num) (by decide) (by norm_num) hc
    rw [local_block_two] at hh
    have hlog : 0 < Real.log 887 := Real.log_pos (by norm_num)
    linarith

theorem local_tail_example : logTail 2697 110042994 = 3*Real.log 887 := by
  have hsf : Squarefree (55021497*2 : ℕ) :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, lifted_squarefree,
      (by norm_num : Nat.Prime 2).squarefree⟩
  have hh := logTail_eq_neg_crossingBoundary 2697 55021497 2 hsf
    (by norm_num) (by norm_num) (by norm_num)
  rw [new_boundary, sum_singleton, local_block_two] at hh
  simpa using hh

theorem local_tail_positive : 0 < logTail 2697 110042994 := by
  rw [local_tail_example]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem local_smaller_sides : smallerSide 2697 55021497 1 = 16 ∧
    smallerSide 2697 55021497 2 = 12 := by
  simp only [smallerSide, lifted_divisors]
  decide

theorem local_mass_example : crossingMass 2697 55021497 2 = 12 ∧
    (∑ b ∈ boundary 2697 55021497 2, (smallerSide 2697 55021497 b : ℝ)) = 28 := by
  norm_num [crossingMass, new_boundary, old_boundary,
    local_smaller_sides.1, local_smaller_sides.2]

theorem local_strict_mass_improvement : crossingMass 2697 55021497 2 <
    ∑ b ∈ boundary 2697 55021497 2, (smallerSide 2697 55021497 b : ℝ) := by
  rw [local_mass_example.1, local_mass_example.2]
  norm_num

private theorem band_squarefree : Squarefree (((3*5)*(7*67))*418 : ℕ) := by
  have hf : (418 : ℕ) = 2*(11*19) := by norm_num
  rw [hf, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff,
    Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
  exact ⟨by decide,
    ⟨by decide,
      ⟨by decide, (by norm_num : Nat.Prime 3).squarefree,
        (by norm_num : Nat.Prime 5).squarefree⟩,
      ⟨by decide, (by norm_num : Nat.Prime 7).squarefree,
        (by norm_num : Nat.Prime 67).squarefree⟩⟩,
    ⟨by decide, (by norm_num : Nat.Prime 2).squarefree,
      ⟨by decide, (by norm_num : Nat.Prime 11).squarefree,
        (by norm_num : Nat.Prime 19).squarefree⟩⟩⟩

/-- The two cancelling divisors do not divide one another. -/
theorem non_nested_band : fourPrimeBand 1500 3 5 7 67 418 = {19,22} ∧
    ¬(19 : ℕ) ∣ 22 ∧ ¬(22 : ℕ) ∣ 19 := by decide

private theorem mu_twenty_two : ArithmeticFunction.moebius 22 = 1 := by
  rw [show (22 : ℕ) = 2*11 by norm_num,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2),
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 11)]
  norm_num

theorem non_nested_band_coefficient : bandMobius 1500 3 5 7 67 418 = 0 := by
  norm_num [bandMobius, non_nested_band.1, mu_twenty_two,
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 19)]

theorem non_nested_band_block_values :
    partialBlock 1500 7035 418 19 = Real.log 105 - Real.log 67 ∧
    partialBlock 1500 7035 418 22 = Real.log 67 - Real.log 105 := by
  have h1 := fourPrimeBand_block 1500 3 5 7 67 418 19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) band_squarefree (by rw [non_nested_band.1]; simp)
  have h2 := fourPrimeBand_block 1500 3 5 7 67 418 22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) band_squarefree (by rw [non_nested_band.1]; simp)
  norm_num [mu_twenty_two,
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 19)] at h1 h2
  exact ⟨by linarith [h1], h2⟩

theorem non_nested_band_cancels :
    0 < partialBlock 1500 7035 418 19 ∧ partialBlock 1500 7035 418 22 < 0 ∧
    partialBlock 1500 7035 418 19 + partialBlock 1500 7035 418 22 = 0 := by
  rw [non_nested_band_block_values.1, non_nested_band_block_values.2]
  have hlog : Real.log (67 : ℝ) < Real.log (105 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨sub_pos.mpr hlog, sub_neg.mpr hlog, by ring⟩

/-- Strict improvement relative to the latest surviving-boundary majorant,
with a cutoff below the square root of the ambient integer. -/
theorem non_nested_band_strict_improvement : (1500 : ℕ)^2 < 2940630 ∧
    crossingBandBound 1500 3 5 7 67 418 <
      crossingMass 1500 7035 418 * Real.log 2940630 := by
  refine ⟨by norm_num, ?_⟩
  have hh := crossingBandBound_add_saving_le_crossingMass 1500 3 5 7 67 418
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) band_squarefree
  norm_num [non_nested_band.1, non_nested_band_coefficient] at hh
  have hgap : 0 < |Real.log (67 : ℝ) - Real.log (105 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num))))
  linarith

end GoldbachCircleToolkit.MobiusPrimePairBlockDemo
