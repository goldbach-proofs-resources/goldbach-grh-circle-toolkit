/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.FejerSamplingKit

/-!
# Dyadic Shift Operator Run-Boundary Spectral Inverse Lower Bound

Pure-Mathlib formalization of the binary run-boundary spectral inverse lower bound
for the dyadic shift averaging operator (reusing `GoldbachCircleToolkit.distInt` from
`FejerSamplingKit`):
1. `jumpIndices` & `bitRunBoundaries`: count of adjacent binary digit transitions `r(ξ)`
   among the lowest `M` bits of `ξ`.
2. `one_sub_cos_ge_eight_sq` & `one_sub_cos_ge_eight_distInt_sq`: elementary quadratic
   lower bound `8 * (distInt x)² ≤ 1 - cos(2π x)`.
3. `isolatedParitySubset` & `isolatedJumpIndices`: parity-isolated transition subset with
   pairwise spacing `≥ 2` and cardinality at least `r(ξ) / 2`.
4. `distInt_dyadicShift_ge_sixth` & `dyadicShiftOp_eigen_realPart_lower`: lower bound
   `(1/9) * r(ξ) / M ≤ (1/M) ∑_{a < M} (1 - cos(2π ξ 2^a / 2^M))`.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.DyadicShiftOperatorSpectralInverse

open Finset
open GoldbachCircleToolkit (distInt)


/-- Set of bit positions `j < M - 1` where adjacent binary digits of `ξ` differ. -/
def jumpIndices (M ξ : ℕ) : Finset ℕ :=
  (Finset.range (M - 1)).filter (fun j => Nat.testBit ξ (j + 1) ≠ Nat.testBit ξ j)

/-- Number of binary run boundaries `r(ξ)` among the lowest `M` bits of `ξ`. -/
def bitRunBoundaries (M ξ : ℕ) : ℕ :=
  (jumpIndices M ξ).card

/-- Elementary quadratic lower bound `8 t² ≤ 1 - cos(2πt)` for `|t| ≤ 1/2`. -/
theorem one_sub_cos_ge_eight_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    8 * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t) := by
  have hcos : 1 - Real.cos (2 * Real.pi * t) = 2 * (Real.sin (Real.pi * t)) ^ 2 := by
    have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hp := Real.pi_pos
  have hsin_abs : 2 * |t| ≤ Real.sin (Real.pi * |t|) := by
    have hsin := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith)
    have he : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rwa [he] at hsin
  have hsq_abs : (2 * |t|) ^ 2 ≤ (Real.sin (Real.pi * |t|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_abs 2
  have hsin_sq_eq : (Real.sin (Real.pi * |t|)) ^ 2 = (Real.sin (Real.pi * t)) ^ 2 := by
    rcases abs_cases t with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
    · rw [ht_eq]
    · rw [ht_eq, mul_neg, Real.sin_neg, neg_sq]
  have h4sq : 4 * t ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    rw [← hsin_sq_eq]
    calc
      4 * t ^ 2 = (2 * |t|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ (Real.sin (Real.pi * |t|)) ^ 2 := hsq_abs
  rw [hcos]
  linarith

/-- Integer-periodic version of `one_sub_cos_ge_eight_sq`: `8 * (distInt x)² ≤ 1 - cos(2πx)`. -/
theorem one_sub_cos_ge_eight_distInt_sq (x : ℝ) :
    8 * (distInt x) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  let t : ℝ := x - (round x : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * t) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * t + (round x : ℝ) * (2 * Real.pi) := by
      dsimp [t]
      ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  have hsq : (distInt x) ^ 2 = t ^ 2 := by
    dsimp [distInt, t]
    exact sq_abs _
  rw [hcos, hsq]
  exact one_sub_cos_ge_eight_sq ht

/-- Parity-isolated subset construction: extracts either the even or odd elements of `S`,
yielding pairwise distance `≥ 2` and cardinality at least `S.card / 2`. -/
def isolatedParitySubset (S : Finset ℕ) : Finset ℕ :=
  if (S.filter Even).card ≥ (S.filter Odd).card then S.filter Even else S.filter Odd

theorem isolatedParitySubset_subset (S : Finset ℕ) :
    isolatedParitySubset S ⊆ S := by
  unfold isolatedParitySubset
  split_ifs <;> exact Finset.filter_subset _ _

theorem isolatedParitySubset_spaced (S : Finset ℕ) :
    ∀ ⦃i j : ℕ⦄, i ∈ isolatedParitySubset S → j ∈ isolatedParitySubset S → i ≠ j →
      2 ≤ i - j ∨ 2 ≤ j - i := by
  intro i j hi hj hne
  unfold isolatedParitySubset at hi hj
  split_ifs at hi hj with hge
  · have hiE : Even i := (Finset.mem_filter.mp hi).2
    have hjE : Even j := (Finset.mem_filter.mp hj).2
    rcases hiE with ⟨a, ha⟩
    rcases hjE with ⟨b, hb⟩
    omega
  · have hiO : Odd i := (Finset.mem_filter.mp hi).2
    have hjO : Odd j := (Finset.mem_filter.mp hj).2
    rcases hiO with ⟨a, ha⟩
    rcases hjO with ⟨b, hb⟩
    omega

theorem isolatedParitySubset_card_ge (S : Finset ℕ) :
    S.card ≤ 2 * (isolatedParitySubset S).card := by
  have hunion : S = S.filter Even ∪ S.filter Odd := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inl ⟨hn, he⟩
      · exact Or.inr ⟨hn, ho⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hsum : S.card ≤ (S.filter Even).card + (S.filter Odd).card := by
    calc
      S.card = (S.filter Even ∪ S.filter Odd).card := by rw [← hunion]
      _ ≤ (S.filter Even).card + (S.filter Odd).card := Finset.card_union_le _ _
  unfold isolatedParitySubset
  split_ifs with hge <;> omega

/-- Isolated subset of binary run transition indices with spacing `≥ 2` and card `≥ r(ξ)/2`. -/
def isolatedJumpIndices (M ξ : ℕ) : Finset ℕ :=
  isolatedParitySubset (jumpIndices M ξ)

theorem isolatedJumpIndices_card_ge (M ξ : ℕ) :
    bitRunBoundaries M ξ ≤ 2 * (isolatedJumpIndices M ξ).card :=
  isolatedParitySubset_card_ge (jumpIndices M ξ)

/-- Key dyadic window lemma: at any binary run boundary `j < M - 1` (`2 ≤ M`), the shift
`a = M - 2 - j` places `(ξ * 2^a) / 2^M` in `[1/4, 3/4)` mod `1`, hence `distInt ≥ 1/6`. -/
theorem distInt_dyadicShift_ge_sixth {M ξ j : ℕ} (hM : 2 ≤ M) (hj : j < M - 1)
    (hjump : Nat.testBit ξ (j + 1) ≠ Nat.testBit ξ j) :
    (1 / 6 : ℝ) ≤ distInt (((ξ * 2 ^ (M - 2 - j) : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)) := by
  set m : ℕ := M - 2
  set a : ℕ := m - j
  have hM_eq : M = m + 2 := by omega
  have hja : j + a = m := by omega
  have hj1a : (j + 1) + a = m + 1 := by omega
  set q : ℕ := (ξ * 2 ^ a) / 2 ^ M
  set r : ℕ := (ξ * 2 ^ a) % 2 ^ M
  have hdivmod : q * 2 ^ M + r = ξ * 2 ^ a := by
    rw [mul_comm q (2 ^ M)]
    exact Nat.div_add_mod (ξ * 2 ^ a) (2 ^ M)
  have hr_lt_M : r < 2 ^ M := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) M)
  have h2m_pos : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
  have h2M_eq : 2 ^ M = 4 * 2 ^ m := by
    rw [hM_eq, pow_add]
    ring
  have hr_bit_m : r.testBit m = ξ.testBit j := by
    have h1 : r.testBit m = (ξ * 2 ^ a).testBit m :=
      (Nat.testBit_mod_two_pow (ξ * 2 ^ a) M m).trans (by simp [show m < M by omega])
    have h2 : (ξ * 2 ^ a).testBit (a + j) = ξ.testBit j := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp
    rw [h1, show m = a + j by omega, h2]
  have hr_bit_m1 : r.testBit (m + 1) = ξ.testBit (j + 1) := by
    have h1 : r.testBit (m + 1) = (ξ * 2 ^ a).testBit (m + 1) :=
      (Nat.testBit_mod_two_pow (ξ * 2 ^ a) M (m + 1)).trans (by simp [show m + 1 < M by omega])
    have h2 : (ξ * 2 ^ a).testBit (a + (j + 1)) = ξ.testBit (j + 1) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp
    rw [h1, show m + 1 = a + (j + 1) by omega, h2]
  set hi : ℕ := r / 2 ^ m
  have hhi_lt : hi < 4 := by
    dsimp [hi]
    rw [Nat.div_lt_iff_lt_mul h2m_pos]
    omega
  have hhi_bit0 : hi.testBit 0 = r.testBit m := by
    dsimp [hi]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, add_zero]
  have hhi_bit1 : hi.testBit 1 = r.testBit (m + 1) := by
    dsimp [hi]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hhi_ne : hi.testBit 1 ≠ hi.testBit 0 := by
    rw [hhi_bit1, hhi_bit0, hr_bit_m1, hr_bit_m]
    exact hjump
  have hhi_cases : hi = 1 ∨ hi = 2 := by
    have hhi_le : hi ≤ 3 := Nat.lt_succ_iff.mp hhi_lt
    rcases Nat.eq_or_lt_of_le hhi_le with h3 | hlt3
    · exfalso
      have hb1 : (3 : ℕ).testBit 1 = true := by decide
      have hb0 : (3 : ℕ).testBit 0 = true := by decide
      rw [h3, hb1, hb0] at hhi_ne
      exact hhi_ne rfl
    · have hhi_le2 : hi ≤ 2 := Nat.lt_succ_iff.mp hlt3
      rcases Nat.eq_or_lt_of_le hhi_le2 with h2 | hlt2
      · exact Or.inr h2
      · have hhi_le1 : hi ≤ 1 := Nat.lt_succ_iff.mp hlt2
        rcases Nat.eq_or_lt_of_le hhi_le1 with h1 | hlt1
        · exact Or.inl h1
        · exfalso
          have h0 : hi = 0 := Nat.lt_one_iff.mp hlt1
          rw [h0] at hhi_ne
          simp at hhi_ne
  have hr_decomp : hi * 2 ^ m + r % 2 ^ m = r := by
    rw [mul_comm hi (2 ^ m)]
    exact Nat.div_add_mod r (2 ^ m)
  have hrem_lt : r % 2 ^ m < 2 ^ m := Nat.mod_lt r h2m_pos
  have hr_bounds : 2 ^ m ≤ r ∧ r < 3 * 2 ^ m := by
    rcases hhi_cases with h1 | h2
    · rw [h1, one_mul] at hr_decomp
      omega
    · rw [h2] at hr_decomp
      omega
  have h2M_posR : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
  have hr_frac_bounds :
      (1 / 4 : ℝ) ≤ (r : ℝ) / ((2 ^ M : ℕ) : ℝ) ∧
        (r : ℝ) / ((2 ^ M : ℕ) : ℝ) ≤ (3 / 4 : ℝ) := by
    have h2M_R : ((2 ^ M : ℕ) : ℝ) = 4 * ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast h2M_eq
    have hr_loR : ((2 ^ m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_bounds.1
    have hr_hiR : (r : ℝ) ≤ 3 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hr_bounds.2.le
    rw [h2M_R]
    have h2m_posR : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_pos
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  have hsplit :
      ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ) =
        (q : ℝ) + (r : ℝ) / ((2 ^ M : ℕ) : ℝ) := by
    have hdivmodR : (q : ℝ) * ((2 ^ M : ℕ) : ℝ) + (r : ℝ) = ((ξ * 2 ^ a : ℕ) : ℝ) := by
      exact_mod_cast hdivmod
    rw [← hdivmodR]
    field_simp [h2M_posR.ne']
  set x : ℝ := ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)
  have hquarter : (1 / 4 : ℝ) ≤ distInt x := by
    dsimp [distInt]
    set k : ℤ := (q : ℤ) - round x
    have hx_sub :
        x - (round x : ℝ) = (k : ℝ) + (r : ℝ) / ((2 ^ M : ℕ) : ℝ) := by
      dsimp [k]
      rw [hsplit]
      push_cast
      ring
    rw [hx_sub]
    rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      have hneg : (k : ℝ) + (r : ℝ) / ((2 ^ M : ℕ) : ℝ) ≤ -(1 / 4 : ℝ) := by
        linarith [hr_frac_bounds.2]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [hk_zero, Int.cast_zero, zero_add, abs_of_nonneg (by linarith [hr_frac_bounds.1])]
      exact hr_frac_bounds.1
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith [hr_frac_bounds.1])]
      linarith [hr_frac_bounds.1]
  linarith

/-- Dyadic shift operator spectral inverse lower bound:
`(1 / 9) * r(ξ) / M ≤ (1 / M) * ∑_{a < M} (1 - cos(2π ξ 2^a / 2^M))`. -/
theorem dyadicShiftOp_eigen_realPart_lower (M ξ : ℕ) :
    (1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ) / (M : ℝ) ≤
      (1 / (M : ℝ)) *
        ∑ a ∈ Finset.range M,
          (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) := by
  by_cases hM : M < 2
  · have hM1 : M - 1 = 0 := by omega
    have hrun0 : bitRunBoundaries M ξ = 0 := by
      simp [bitRunBoundaries, jumpIndices, hM1]
    rw [hrun0]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    linarith [Real.cos_le_one (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))]
  · have hM2 : 2 ≤ M := by omega
    set J := isolatedJumpIndices M ξ
    set f : ℕ → ℕ := fun j => M - 2 - j
    set A := J.image f
    have hJ_sub : J ⊆ jumpIndices M ξ := isolatedParitySubset_subset (jumpIndices M ξ)
    have hA_sub : A ⊆ Finset.range M := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      have hj_lt : j < M - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp (hJ_sub hj)).1)
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    have hf_inj : Set.InjOn f (J : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < M - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp (hJ_sub hj₁)).1)
      have h2 : j₂ < M - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp (hJ_sub hj₂)).1)
      dsimp [f] at heq
      omega
    have hA_card : A.card = J.card := Finset.card_image_of_injOn hf_inj
    have hrun_le : (bitRunBoundaries M ξ : ℝ) ≤ 2 * (A.card : ℝ) := by
      rw [hA_card]
      exact_mod_cast isolatedJumpIndices_card_ge M ξ
    have hterm_ge : ∀ a ∈ A,
        (2 / 9 : ℝ) ≤
          1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      have hj_mem := Finset.mem_filter.mp (hJ_sub hj)
      have hj_lt : j < M - 1 := Finset.mem_range.mp hj_mem.1
      have hdist := distInt_dyadicShift_ge_sixth hM2 hj_lt hj_mem.2
      have hcos :=
        one_sub_cos_ge_eight_distInt_sq (((ξ * 2 ^ f j : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))
      have hsq : (1 / 6 : ℝ) ^ 2 ≤ (distInt (((ξ * 2 ^ f j : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hdist 2
      have hmul_assoc :
          2 * Real.pi * (((ξ * 2 ^ f j : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)) =
            2 * Real.pi * ((ξ * 2 ^ f j : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ) := by ring
      rw [hmul_assoc] at hcos
      linarith
    have hsum_A : (A.card : ℝ) * (2 / 9 : ℝ) ≤
        ∑ a ∈ A,
          (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) := by
      calc
        (A.card : ℝ) * (2 / 9 : ℝ) = ∑ _a ∈ A, (2 / 9 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A,
              (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm_ge
    have hsum_range :
        ∑ a ∈ A,
            (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) ≤
          ∑ a ∈ Finset.range M,
            (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun a _ _ => ?_
      linarith [Real.cos_le_one (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))]
    have hsum_total :
        (1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ) ≤
          ∑ a ∈ Finset.range M,
            (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) := by
      linarith
    have hdiv :
        ((1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ)) * (1 / (M : ℝ)) ≤
          (∑ a ∈ Finset.range M,
            (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)))) *
              (1 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_total (by positivity)
    calc
      (1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ) / (M : ℝ)
          = ((1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ)) * (1 / (M : ℝ)) := by ring
      _ ≤ (∑ a ∈ Finset.range M,
            (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)))) *
              (1 / (M : ℝ)) := hdiv
      _ = (1 / (M : ℝ)) *
            ∑ a ∈ Finset.range M,
              (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) := by
          ring

end GoldbachCircleToolkit.DyadicShiftOperatorSpectralInverse
