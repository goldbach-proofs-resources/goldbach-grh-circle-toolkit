/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

/-!
# Dyadic Exponential Sum Large-Value Counting and Orbit Retention

Pure-Mathlib formalization for dyadic exponential sums `G(L, α) = ∑_{u < L} e(2^(u+1) α)`:
1. Deterministic two-block split, cell oscillation, and odd-modulus equivariance (`norm_eChar_sub_le`,
   `dyadicExpSum_two_block_split`, `dyadicExpSum_tail_norm_le`, `dyadicExpSum_sub_norm_le`,
   `dyadicExpSum_sub_norm_le_four_pi`, `card_units_filter_mul_two_pow_eq`,
   `dyadicExpSum_odd_mul_two_pow_shift`, `card_rationalShift_mem_Ico_le`).
2. Dyadic Hoeffding moment inequality (`dyadic_hoeffding_exp_moment`) via `cosh y ≤ exp (y^2 / 2)`
   and 4-direction complex grid counting (`card_dyadic_grid_large_norm_le`).
3. Continuous Lebesgue measure Gaussian tail bound `dyadicExpSum_gaussian_tail_measure_le` on `[0, 1)`.
4. Odd-modulus sparse large-value counting `card_large_dyadicExpSum_odd_mod_le` (no exceptional moduli).
5. `×2` orbit retention inequalities `dyadicExpSum_orbit_retention_real`,
   `dyadicExpSum_orbit_retention`, and `dyadicExpSum_orbit_retention_step_one`.
-/

open scoped BigOperators
open Finset
open GoldbachCircleToolkit.ContinuousParseval (eChar eChar_zero eChar_add eChar_int norm_eChar)

namespace GoldbachCircleToolkit.DyadicExpSumOrbitCounting

/-! ### Part 1: Additive Character Helpers, Two-Block Split, Lipschitz Oscillation, and Odd-Modulus Equiv -/

private theorem eChar_half (t : ℝ) : eChar (t + 1 / 2) = -eChar t := by
  rw [eChar_add]
  have hhalf : eChar (1 / 2 : ℝ) = -1 := by
    unfold eChar
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]
  rw [hhalf, mul_neg_one]

private theorem eChar_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) :
    eChar x = eChar y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, eChar_add, eChar_int, mul_one]

/-- Circle arc-length Lipschitz bound: `‖e(x) - e(y)‖ ≤ 2 * π * |x - y|`,
specialized for `GoldbachCircleToolkit.ContinuousParseval.eChar`. -/
theorem norm_eChar_sub_le (x y : ℝ) :
    ‖eChar x - eChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : eChar x - eChar y = eChar y * (eChar (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eChar_add]
    congr 1
    ring_nf
  rw [hfac, norm_mul, norm_eChar, one_mul]
  unfold eChar
  have hcomm : 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcomm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]

/-- Dyadic exponential sum `G(L, α) = ∑_{u < L} e(2^(u+1) α)`. -/
noncomputable def dyadicExpSum (L : ℕ) (α : ℝ) : ℂ :=
  ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)

theorem dyadicExpSum_eq_of_int_sub (L : ℕ) {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) :
    dyadicExpSum L x = dyadicExpSum L y := by
  unfold dyadicExpSum
  refine Finset.sum_congr rfl fun u _ => ?_
  refine eChar_eq_of_int_sub (k := ((2 ^ (u + 1) : ℕ) : ℤ) * k) ?_
  calc
    ((2 ^ (u + 1) : ℕ) : ℝ) * x - ((2 ^ (u + 1) : ℕ) : ℝ) * y
        = ((2 ^ (u + 1) : ℕ) : ℝ) * (x - y) := by ring
    _ = ((2 ^ (u + 1) : ℕ) : ℝ) * (k : ℝ) := by rw [h]
    _ = (((((2 ^ (u + 1) : ℕ) : ℤ) * k : ℤ) : ℝ)) := by push_cast; ring

/-- Two-block split of `dyadicExpSum L α` when `2 * ℓ ≤ L`. -/
theorem dyadicExpSum_two_block_split {L ℓ : ℕ} (hℓ : 2 * ℓ ≤ L) (α : ℝ) :
    dyadicExpSum L α =
      dyadicExpSum ℓ α +
      dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α) +
      ∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α) := by
  unfold dyadicExpSum
  have h1 :
      ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α) =
        (∑ u ∈ Finset.range (2 * ℓ), eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)) +
        (∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hℓ]
  have h2 :
      ∑ u ∈ Finset.range (2 * ℓ), eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α) =
        (∑ u ∈ Finset.range ℓ, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)) +
        (∑ u ∈ Finset.range ℓ, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ ℓ : ℕ) : ℝ) * α))) := by
    rw [show 2 * ℓ = ℓ + ℓ by omega, Finset.sum_range_add]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun u _ => ?_)
    have hpow : (((2 ^ (ℓ + u + 1) : ℕ) : ℝ) * α) =
        ((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ ℓ : ℕ) : ℝ) * α) := by
      rw [show ℓ + u + 1 = (u + 1) + ℓ by omega, pow_add]
      push_cast
      ring
    rw [hpow]
  rw [h1, h2]

/-- Tail bound for the remaining `L - 2 * ℓ` terms in the two-block split. -/
theorem dyadicExpSum_tail_norm_le {L ℓ : ℕ} (_hℓ : 2 * ℓ ≤ L) (α : ℝ) :
    ‖∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)‖ ≤
      ((L - 2 * ℓ : ℕ) : ℝ) := by
  calc
    ‖∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)‖
        ≤ ∑ u ∈ Finset.Ico (2 * ℓ) L, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
    _ = ∑ _u ∈ Finset.Ico (2 * ℓ) L, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => norm_eChar _
    _ = ((L - 2 * ℓ : ℕ) : ℝ) := by
          simp [Nat.card_Ico]

private theorem sum_two_pow_succ_eq (ℓ : ℕ) :
    ∑ u ∈ Finset.range ℓ, ((2 ^ (u + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + 1) - 2 := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Lipschitz oscillation bound for `dyadicExpSum ℓ` over arbitrary real frequencies. -/
theorem dyadicExpSum_sub_norm_le (ℓ : ℕ) (θ₁ θ₂ : ℝ) :
    ‖dyadicExpSum ℓ θ₁ - dyadicExpSum ℓ θ₂‖ ≤
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * |θ₁ - θ₂| := by
  unfold dyadicExpSum
  rw [← Finset.sum_sub_distrib]
  have h1 :
      ‖∑ u ∈ Finset.range ℓ,
          (eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₁) - eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₂))‖ ≤
        ∑ u ∈ Finset.range ℓ,
          ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₁) - eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₂)‖ :=
    norm_sum_le _ _
  have h2 :
      ∑ u ∈ Finset.range ℓ,
          ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₁) - eChar (((2 ^ (u + 1) : ℕ) : ℝ) * θ₂)‖ ≤
        ∑ u ∈ Finset.range ℓ, (2 * Real.pi * |θ₁ - θ₂|) * ((2 ^ (u + 1) : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hlip := norm_eChar_sub_le (((2 ^ (u + 1) : ℕ) : ℝ) * θ₁) (((2 ^ (u + 1) : ℕ) : ℝ) * θ₂)
    have hmul :
        |((2 ^ (u + 1) : ℕ) : ℝ) * θ₁ - ((2 ^ (u + 1) : ℕ) : ℝ) * θ₂| =
          ((2 ^ (u + 1) : ℕ) : ℝ) * |θ₁ - θ₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmul] at hlip
    linarith
  have h3 :
      ∑ u ∈ Finset.range ℓ, (2 * Real.pi * |θ₁ - θ₂|) * ((2 ^ (u + 1) : ℕ) : ℝ) =
        2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * |θ₁ - θ₂| := by
    rw [← Finset.mul_sum, sum_two_pow_succ_eq]
    ring
  exact (h1.trans h2).trans_eq h3

/-- Oscillation of `dyadicExpSum ℓ` on any interval of width at most `2^(-ℓ)` is at most `4π`. -/
theorem dyadicExpSum_sub_norm_le_four_pi (ℓ : ℕ) {θ₁ θ₂ : ℝ}
    (hwidth : |θ₁ - θ₂| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    ‖dyadicExpSum ℓ θ₁ - dyadicExpSum ℓ θ₂‖ ≤ 4 * Real.pi := by
  have hlip := dyadicExpSum_sub_norm_le ℓ θ₁ θ₂
  have hcoef_nonneg : 0 ≤ 2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (ℓ + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
  have hstep1 :
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * |θ₁ - θ₂| ≤
        2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
    mul_le_mul_of_nonneg_left hwidth hcoef_nonneg
  have hstep2 :
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 4 * Real.pi := by
    have hinv : (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (-(ℓ : ℤ)) = 2 := by
      rw [← zpow_natCast (2 : ℝ) (ℓ + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((ℓ + 1 : ℕ) : ℤ) + -(ℓ : ℤ) = 1 := by omega
      rw [hexp, zpow_one]
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
    calc
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * (2 : ℝ) ^ (-(ℓ : ℤ))
          = 2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (-(ℓ : ℤ)) - 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
            ring
      _ = 2 * Real.pi * (2 - 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by rw [hinv]
      _ ≤ 2 * Real.pi * 2 := by nlinarith [Real.pi_pos]
      _ = 4 * Real.pi := by ring
  exact (hlip.trans hstep1).trans hstep2

/-- Oscillation of `dyadicExpSum ℓ` on any interval of width at most `2^(-(ℓ+1))` is at most `2π`. -/
theorem dyadicExpSum_sub_norm_le_two_pi (ℓ : ℕ) {θ₁ θ₂ : ℝ}
    (hwidth : |θ₁ - θ₂| ≤ 1 / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) :
    ‖dyadicExpSum ℓ θ₁ - dyadicExpSum ℓ θ₂‖ ≤ 2 * Real.pi := by
  have hlip := dyadicExpSum_sub_norm_le ℓ θ₁ θ₂
  have hcoef_nonneg : 0 ≤ 2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (ℓ + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
  have hstep1 :
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * |θ₁ - θ₂| ≤
        2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * (1 / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hwidth hcoef_nonneg
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  have hstep2 :
      2 * Real.pi * ((2 : ℝ) ^ (ℓ + 1) - 2) * (1 / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) ≤ 2 * Real.pi := by
    push_cast
    have hdiv : ((2 : ℝ) ^ (ℓ + 1) - 2) * (1 / (2 : ℝ) ^ (ℓ + 1)) =
        1 - 2 / (2 : ℝ) ^ (ℓ + 1) := by
      field_simp [hpow_pos.ne']
    rw [mul_assoc, hdiv]
    have hnonneg : 0 ≤ 2 / (2 : ℝ) ^ (ℓ + 1) := by positivity
    nlinarith [Real.pi_pos]
  exact (hlip.trans hstep1).trans hstep2

/-- For any odd modulus `q`, multiplication by `2^ℓ` is an automorphism of `(ZMod q)ˣ`. -/
def oddTwoPowUnit {q : ℕ} (hq : Odd q) (ℓ : ℕ) : (ZMod q)ˣ :=
  (ZMod.unitOfCoprime 2 hq.coprime_two_left) ^ ℓ

theorem oddTwoPowUnit_val_cast {q : ℕ} (hq : Odd q) (ℓ : ℕ) :
    ((oddTwoPowUnit hq ℓ : (ZMod q)ˣ) : ZMod q) = ((2 ^ ℓ : ℕ) : ZMod q) := by
  unfold oddTwoPowUnit
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow]

/-- Explicit bijection `a ↦ (2^ℓ) * a` on `(ZMod q)ˣ` for any odd `q`. -/
def oddMulPowTwoUnitsEquiv {q : ℕ} (hq : Odd q) (ℓ : ℕ) : (ZMod q)ˣ ≃ (ZMod q)ˣ :=
  Equiv.mulLeft (oddTwoPowUnit hq ℓ)

/-- Filtered cardinality on `(ZMod q)ˣ` is invariant under `a ↦ 2^ℓ * a` for every odd `q`. -/
theorem card_units_filter_mul_two_pow_eq {q : ℕ} [NeZero q] (hq : Odd q) (ℓ : ℕ)
    (P : (ZMod q)ˣ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (ZMod q)ˣ).filter (fun a => P (oddTwoPowUnit hq ℓ * a))).card =
      ((Finset.univ : Finset (ZMod q)ˣ).filter P).card := by
  classical
  refine Finset.card_bij (fun a _ => oddTwoPowUnit hq ℓ * a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, ha.2⟩
  · intro a₁ _ a₂ _ hEq
    exact mul_left_cancel hEq
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨(oddTwoPowUnit hq ℓ)⁻¹ * b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [mul_assoc] using hb.2
    · simp

/-- Shift-equivariance of `dyadicExpSum` on `(ZMod q)ˣ`:
for any odd `q ≥ 1`, `G(k, 2^ℓ * (a.val / q + β)) = G(k, ((2^ℓ * a).val / q + 2^ℓ * β))`. -/
theorem dyadicExpSum_odd_mul_two_pow_shift {q : ℕ} [NeZero q] (hq : Odd q) (ℓ k : ℕ)
    (a : (ZMod q)ˣ) (β : ℝ) :
    dyadicExpSum k (((2 ^ ℓ : ℕ) : ℝ) * ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)) =
      dyadicExpSum k
        ((((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) +
          ((2 ^ ℓ : ℕ) : ℝ) * β) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod :
      (((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) ≡ (2 ^ ℓ) * ((a : ZMod q).val : ℕ) [MOD q] := by
    have hz : ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
        (((2 ^ ℓ) * ((a : ZMod q).val : ℕ) : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]
      push_cast
      rw [oddTwoPowUnit_val_cast, ZMod.natCast_zmod_val]
      push_cast
      rfl
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mp hz
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) -
        ((2 ^ ℓ * ((a : ZMod q).val : ℕ) : ℕ) : ℤ) = (q : ℤ) * m := by
    have hz : ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
        (((2 ^ ℓ * ((a : ZMod q).val : ℕ) : ℕ) : ZMod q)) := (ZMod.natCast_eq_natCast_iff _ _ q).2 hmod
    have hsub : ((((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) -
        ((2 ^ ℓ * ((a : ZMod q).val : ℕ) : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hz, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub
  unfold dyadicExpSum
  refine Finset.sum_congr rfl fun u _ => ?_
  refine eChar_eq_of_int_sub (k := -(2 ^ (u + 1) : ℤ) * m) ?_
  have hmR :
      ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) -
        ((2 ^ ℓ : ℕ) : ℝ) * (((a : ZMod q).val : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hm
    push_cast at this ⊢
    exact this
  have hdiff :
      ((2 ^ ℓ : ℕ) : ℝ) * (((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) -
        ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ) = -(m : ℝ) := by
    rw [← sub_div, ← neg_sub, hmR, neg_div]
    field_simp [hq0]
  push_cast
  calc
    ((2 : ℝ) ^ (u + 1)) * (((2 : ℝ) ^ ℓ) * ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)) -
        ((2 : ℝ) ^ (u + 1)) *
          ((((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) +
            ((2 : ℝ) ^ ℓ) * β)
        = ((2 : ℝ) ^ (u + 1)) *
            (((2 ^ ℓ : ℕ) : ℝ) * (((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) -
              ((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) := by
          push_cast
          ring
    _ = ((2 : ℝ) ^ (u + 1)) * -(m : ℝ) := by rw [hdiff]
    _ = -(2 : ℝ) ^ (u + 1) * (m : ℝ) := by ring

/-- Discrete interval counting bound: in any half-open interval `[L₀, L₀ + δ)` with `δ ≥ 0`,
the number of integers `a ∈ [0, q)` such that `a / q + β ∈ [L₀, L₀ + δ)` is at most `⌊q * δ⌋ + 1`. -/
theorem card_rationalShift_mem_Ico_le {q : ℕ} (hq : 0 < q) (L₀ δ β : ℝ) (_hδ : 0 ≤ δ) :
    ((Finset.range q).filter (fun a : ℕ =>
        L₀ ≤ (a : ℝ) / (q : ℝ) + β ∧ (a : ℝ) / (q : ℝ) + β < L₀ + δ)).card ≤
      Nat.floor ((q : ℝ) * δ) + 1 := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set S := (Finset.range q).filter (fun a : ℕ =>
    L₀ ≤ (a : ℝ) / (q : ℝ) + β ∧ (a : ℝ) / (q : ℝ) + β < L₀ + δ)
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := S.exists_min_image (fun a : ℕ => a) hne
    have hsub : S ⊆ Finset.Ico a₀ (a₀ + Nat.floor ((q : ℝ) * δ) + 1) := by
      intro a ha
      have ha_le : a₀ ≤ a := hmin a ha
      have ha₀_mem := (Finset.mem_filter.mp ha₀).2
      have ha_mem := (Finset.mem_filter.mp ha).2
      have hdiff_lt : ((a : ℝ) - (a₀ : ℝ)) / (q : ℝ) < δ := by
        have h1 : (a : ℝ) / (q : ℝ) + β < L₀ + δ := ha_mem.2
        have h2 : L₀ ≤ (a₀ : ℝ) / (q : ℝ) + β := ha₀_mem.1
        have h3 : (a : ℝ) / (q : ℝ) - (a₀ : ℝ) / (q : ℝ) < δ := by linarith
        simpa [sub_div] using h3
      have hdiff_mul : (a : ℝ) - (a₀ : ℝ) < (q : ℝ) * δ := by
        exact ((div_lt_iff₀ hqR).1 hdiff_lt).trans_eq (mul_comm _ _)
      have hnat_diff : ((a - a₀ : ℕ) : ℝ) < (q : ℝ) * δ := by
        rw [Nat.cast_sub ha_le]
        exact hdiff_mul
      have hfloor : a - a₀ ≤ Nat.floor ((q : ℝ) * δ) := by
        have hlt_succ : a - a₀ < Nat.floor ((q : ℝ) * δ) + 1 :=
          Nat.lt_of_not_le fun hge => by
            have hgeR : ((Nat.floor ((q : ℝ) * δ) + 1 : ℕ) : ℝ) ≤ ((a - a₀ : ℕ) : ℝ) := by
              exact_mod_cast hge
            have hltR : (q : ℝ) * δ < ((Nat.floor ((q : ℝ) * δ) : ℝ) + 1) :=
              Nat.lt_floor_add_one _
            push_cast at hgeR
            linarith
        omega
      rw [Finset.mem_Ico]
      omega
    calc
      S.card ≤ (Finset.Ico a₀ (a₀ + Nat.floor ((q : ℝ) * δ) + 1)).card :=
        Finset.card_le_card hsub
      _ = Nat.floor ((q : ℝ) * δ) + 1 := by
        rw [Nat.card_Ico]
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _


/-! ### Part 2: Hoeffding Exponential Moment and Gaussian Tail Measure on [0, 1) -/

/-- Fundamental hyperbolic-Gaussian inequality: `cosh y ≤ exp (y ^ 2 / 2)` for all `y : ℝ`. -/
theorem real_cosh_le_exp_half_sq (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    let h : ℝ → ℝ := fun t => Real.sinh t - t * Real.cosh t
    have hderiv : ∀ t : ℝ, HasDerivAt h (-t * Real.sinh t) t := by
      intro t
      have hd := (Real.hasDerivAt_sinh t).fun_sub ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t))
      refine hd.congr_deriv ?_
      simp only [id_eq, one_mul]
      ring
    have hanti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).hasDerivWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      have hsinh0 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hsinh0
    have h_le_zero : ∀ t : ℝ, 0 ≤ t → h t ≤ 0 := by
      intro t ht
      have hle : h t ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      simp only [h, Real.sinh_zero, zero_mul, Real.cosh_zero, sub_self] at hle
      exact hle
    let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
    have fderiv : ∀ t : ℝ, HasDerivAt f (Real.exp (-(t ^ 2 / 2)) * h t) t := by
      intro t
      have hsq : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-t) t := by
        have h1 := (((hasDerivAt_id t).fun_pow 2).div_const 2).neg
        refine h1.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat]
        ring
      have hf := hsq.exp.fun_mul (Real.hasDerivAt_cosh t)
      refine hf.congr_deriv ?_
      dsimp [h]
      ring
    have fanti : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t _ => (fderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (fderiv t).hasDerivWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h_le_zero t ht0)
    have hf_le : f x ≤ 1 := by
      have hle : f x ≤ f 0 := fanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simpa [f] using hle
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hf_le hpos.le
    calc
      Real.cosh x = (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) * Real.exp (x ^ 2 / 2) := by
        rw [mul_comm (Real.exp (-(x ^ 2 / 2))), mul_assoc, Real.exp_neg,
          inv_mul_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * Real.exp (x ^ 2 / 2) := hmul
      _ = Real.exp (x ^ 2 / 2) := one_mul _
  calc
    Real.cosh y = Real.cosh |y| := (Real.cosh_abs y).symm
    _ ≤ Real.exp (|y| ^ 2 / 2) := hnonneg |y| (abs_nonneg y)
    _ = Real.exp (y ^ 2 / 2) := by rw [sq_abs]

/-- General dyadic Hoeffding exponential moment bound over `2^(n+k)` grid points. -/
theorem dyadic_hoeffding_exp_moment (g : ℝ → ℝ)
    (hhalf : ∀ t, g (t + 1 / 2) = -g t) (hbound : ∀ t, |g t| ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (n k : ℕ) :
    ∑ a ∈ Finset.range (2 ^ (n + k)),
      Real.exp (lam * ∑ j ∈ Finset.range n, g ((2 : ℝ) ^ j * ((a : ℝ) / (2 : ℝ) ^ (n + k)))) ≤
      (2 : ℝ) ^ (n + k) * Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
  have per (t : ℝ) : g (t + 1) = g t := by
    rw [show t + 1 = t + 1 / 2 + 1 / 2 by ring, hhalf, hhalf, neg_neg]
  have perp (t : ℝ) (j : ℕ) : g (t + (j : ℝ)) = g t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, ← add_assoc, per, ih]
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    let B := (2 : ℕ) ^ (n + k)
    have hB : (B : ℝ) = (2 : ℝ) ^ (n + k) := by simp [B]
    have hB0 : (0 : ℝ) < B := by rw [hB]; positivity
    let f := fun a : ℕ => Real.exp (lam * ∑ j ∈ Finset.range (n + 1),
      g ((2 : ℝ) ^ j * ((a : ℝ) / (2 * (B : ℝ)))))
    let U := fun a : ℕ => ∑ j ∈ Finset.range n, g ((2 : ℝ) ^ j * ((a : ℝ) / (B : ℝ)))
    have pair (a : ℕ) : f a + f (B + a) ≤ (2 * Real.exp (lam ^ 2 / 2)) * Real.exp (lam * U a) := by
      let x : ℝ := (a : ℝ) / (2 * (B : ℝ))
      have ha : ((B + a : ℕ) : ℝ) / (2 * (B : ℝ)) = x + 1 / 2 := by
        dsimp [x]
        push_cast
        field_simp [hB0.ne']
        ring
      have tail (j : ℕ) : (2 : ℝ) ^ (j + 1) * x = (2 : ℝ) ^ j * ((a : ℝ) / (B : ℝ)) := by
        dsimp [x]
        rw [pow_succ]
        ring
      have tail' (j : ℕ) : g ((2 : ℝ) ^ (j + 1) * (x + 1 / 2)) = g ((2 : ℝ) ^ j * ((a : ℝ) / (B : ℝ))) := by
        rw [mul_add, tail, show (2 : ℝ) ^ (j + 1) * (1 / 2) = ((2 ^ j : ℕ) : ℝ) by push_cast; ring, perp]
      have hcosh : Real.cosh (lam * g x) ≤ Real.exp (lam ^ 2 / 2) := by
        refine (real_cosh_le_exp_half_sq (lam * g x)).trans (Real.exp_le_exp.mpr ?_)
        have hsq : (lam * g x) ^ 2 ≤ lam ^ 2 := by
          have habs : |lam * g x| ≤ lam := by
            rw [abs_mul, abs_of_nonneg hlam]
            exact mul_le_of_le_one_right hlam (hbound x)
          calc
            (lam * g x) ^ 2 = |lam * g x| ^ 2 := (sq_abs _).symm
            _ ≤ lam ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
      rw [Real.cosh_eq] at hcosh
      simp only [f, ha, show ((a : ℝ) / (2 * (B : ℝ))) = x from rfl, Finset.sum_range_succ',
        pow_zero, one_mul, hhalf, tail, tail']
      dsimp only [U] at *
      simp only [mul_add, Real.exp_add, mul_neg]
      nlinarith only [mul_le_mul_of_nonneg_right hcosh (Real.exp_pos (lam * ∑ j ∈ Finset.range n,
        g ((2 : ℝ) ^ j * ((a : ℝ) / (B : ℝ))))).le]
    have h2n : (2 : ℕ) ^ (n + 1 + k) = B + B := by
      dsimp [B]
      rw [show n + 1 + k = (n + k) + 1 by omega, pow_succ]
      omega
    have h2r : (2 : ℝ) ^ (n + 1 + k) = 2 * (B : ℝ) := by
      rw [hB, show n + 1 + k = (n + k) + 1 by omega, pow_succ, mul_comm]
    rw [h2n, h2r]
    change (∑ a ∈ Finset.range (B + B), f a) ≤ _
    rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
    calc
      ∑ a ∈ Finset.range B, (f a + f (B + a))
          ≤ ∑ a ∈ Finset.range B, (2 * Real.exp (lam ^ 2 / 2)) * Real.exp (lam * U a) :=
            Finset.sum_le_sum fun a _ => pair a
      _ = (2 * Real.exp (lam ^ 2 / 2)) * ∑ a ∈ Finset.range B, Real.exp (lam * U a) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.exp (lam ^ 2 / 2)) * ((2 : ℝ) ^ (n + k) * Real.exp ((n : ℝ) * lam ^ 2 / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [U, hB] using ih k
      _ = 2 * (B : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2) := by
            rw [hB]
            have hexp : Real.exp (lam ^ 2 / 2) * Real.exp ((n : ℝ) * lam ^ 2 / 2) =
                Real.exp (((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring
            calc
              2 * Real.exp (lam ^ 2 / 2) * ((2 : ℝ) ^ (n + k) * Real.exp ((n : ℝ) * lam ^ 2 / 2))
                  = 2 * (2 : ℝ) ^ (n + k) * (Real.exp (lam ^ 2 / 2) * Real.exp ((n : ℝ) * lam ^ 2 / 2)) := by
                    ring
              _ = 2 * (2 : ℝ) ^ (n + k) * Real.exp (((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2) := by
                    rw [hexp]

private theorem card_dyadic_real_proj_ge_le (g : ℝ → ℝ)
    (hhalf : ∀ t, g (t + 1 / 2) = -g t) (hbound : ∀ t, |g t| ≤ 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    (((Finset.range (2 ^ ℓ)).filter (fun b : ℕ =>
        R₀ ≤ ∑ j ∈ Finset.range ℓ, g ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ)))).card : ℝ) ≤
      (2 : ℝ) ^ ℓ * Real.exp (- R₀ ^ 2 / (2 * (ℓ : ℝ))) := by
  classical
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let lam : ℝ := R₀ / (ℓ : ℝ)
  have hlam : 0 ≤ lam := div_nonneg hR₀ hℓpos.le
  let Z := fun b : ℕ => ∑ j ∈ Finset.range ℓ, g ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ))
  let S := (Finset.range (2 ^ ℓ)).filter (fun b : ℕ => R₀ ≤ Z b)
  have hmarkov : (S.card : ℝ) * Real.exp (lam * R₀) ≤
      (2 : ℝ) ^ ℓ * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by
    calc
      (S.card : ℝ) * Real.exp (lam * R₀)
          = ∑ _b ∈ S, Real.exp (lam * R₀) := by simp
      _ ≤ ∑ b ∈ S, Real.exp (lam * Z b) := by
          refine Finset.sum_le_sum fun b hb => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hb).2 hlam
      _ ≤ ∑ b ∈ Finset.range (2 ^ ℓ), Real.exp (lam * Z b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ (ℓ + 0) * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by
          simpa [Z] using dyadic_hoeffding_exp_moment g hhalf hbound hlam ℓ 0
      _ = (2 : ℝ) ^ ℓ * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by simp
  have hexp_eq : (ℓ : ℝ) * lam ^ 2 / 2 - lam * R₀ = - R₀ ^ 2 / (2 * (ℓ : ℝ)) := by
    dsimp [lam]
    field_simp [hℓpos.ne']
    ring
  have hpos : 0 < Real.exp (lam * R₀) := Real.exp_pos _
  have hdiv := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (-(lam * R₀))).le
  calc
    (S.card : ℝ) = ((S.card : ℝ) * Real.exp (lam * R₀)) * Real.exp (-(lam * R₀)) := by
      rw [mul_assoc, Real.exp_neg, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ ((2 : ℝ) ^ ℓ * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2)) * Real.exp (-(lam * R₀)) := hdiv
    _ = (2 : ℝ) ^ ℓ * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2 - lam * R₀) := by
      rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ = (2 : ℝ) ^ ℓ * Real.exp (- R₀ ^ 2 / (2 * (ℓ : ℝ))) := by rw [hexp_eq]

/-- Discrete 4-direction Hoeffding grid counting bound on `range (2^(ℓ+1))`. -/
theorem card_dyadic_grid_large_norm_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R₁ : ℝ} (hR₁ : 0 ≤ R₁) :
    (((Finset.range (2 ^ (ℓ + 1))).filter (fun a : ℕ =>
        R₁ ≤ ‖dyadicExpSum ℓ ((a : ℝ) / (2 : ℝ) ^ (ℓ + 1))‖)).card : ℝ) ≤
      4 * (2 : ℝ) ^ (ℓ + 1) * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
  classical
  let A := (Finset.range (2 ^ (ℓ + 1))).filter (fun a : ℕ =>
    R₁ ≤ ‖dyadicExpSum ℓ ((a : ℝ) / (2 : ℝ) ^ (ℓ + 1))‖)
  let B := (Finset.range (2 ^ ℓ)).filter (fun b : ℕ =>
    R₁ ≤ ‖∑ j ∈ Finset.range ℓ, eChar ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ))‖)
  have hshift_eq (a : ℕ) :
      dyadicExpSum ℓ ((a : ℝ) / (2 : ℝ) ^ (ℓ + 1)) =
        ∑ j ∈ Finset.range ℓ, eChar ((2 : ℝ) ^ j * ((a : ℝ) / (2 : ℝ) ^ ℓ)) := by
    unfold dyadicExpSum
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    rw [pow_succ]
    ring
  have hper_eq (b : ℕ) :
      dyadicExpSum ℓ (((2 ^ ℓ + b : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1)) =
        ∑ j ∈ Finset.range ℓ, eChar ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ)) := by
    rw [hshift_eq (2 ^ ℓ + b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine eChar_eq_of_int_sub (k := ((2 ^ j : ℕ) : ℤ)) ?_
    have hpow : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    push_cast
    calc
      (2 : ℝ) ^ j * (((2 : ℝ) ^ ℓ + (b : ℝ)) / (2 : ℝ) ^ ℓ) - (2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ)
          = (2 : ℝ) ^ j * ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ) := by ring
      _ = (2 : ℝ) ^ j * 1 := by rw [div_self hpow]
      _ = (2 : ℝ) ^ j := mul_one _
  have hA_le_2B : A.card ≤ 2 * B.card := by
    let A₁ := A.filter (fun a => a < 2 ^ ℓ)
    let A₂ := A.filter (fun a => 2 ^ ℓ ≤ a)
    have hsplit : A = A₁ ∪ A₂ := by
      ext a
      by_cases hlt : a < 2 ^ ℓ
      · have hn : ¬ (2 ^ ℓ ≤ a) := by omega
        simp [A₁, A₂, hlt, hn]
      · have hge : 2 ^ ℓ ≤ a := by omega
        simp [A₁, A₂, hlt, hge]
    have h1 : A₁.card ≤ B.card := by
      refine Finset.card_le_card fun a ha => ?_
      have ha' := (Finset.mem_filter.mp ha).1
      have hlt := (Finset.mem_filter.mp ha).2
      have hmem := Finset.mem_filter.mp ha'
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      simpa [hshift_eq a] using hmem.2
    have h2 : A₂.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun a => a - 2 ^ ℓ) ?_ ?_
      · intro a ha
        have ha_fin := Finset.mem_coe.mp ha
        have ha' := (Finset.mem_filter.mp ha_fin).1
        have hge := (Finset.mem_filter.mp ha_fin).2
        have hmem := Finset.mem_filter.mp ha'
        have hlt : a < 2 ^ (ℓ + 1) := Finset.mem_range.mp hmem.1
        have hsub_lt : a - 2 ^ ℓ < 2 ^ ℓ := by
          have hlt2 : a < 2 * 2 ^ ℓ := by simpa [pow_succ'] using hlt
          omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, ?_⟩)
        have ha_eq : 2 ^ ℓ + (a - 2 ^ ℓ) = a := by omega
        have hR := hmem.2
        rw [← ha_eq, hper_eq (a - 2 ^ ℓ)] at hR
        exact hR
      · intro a₁ ha₁ a₂ ha₂ heq
        have hge₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
        have hge₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
        dsimp at heq
        omega
    calc
      A.card = (A₁ ∪ A₂).card := by rw [hsplit]
      _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
      _ ≤ B.card + B.card := Nat.add_le_add h1 h2
      _ = 2 * B.card := by omega
  let g₁ : ℝ → ℝ := fun t => (eChar t).re
  let g₂ : ℝ → ℝ := fun t => -(eChar t).re
  let g₃ : ℝ → ℝ := fun t => (eChar t).im
  let g₄ : ℝ → ℝ := fun t => -(eChar t).im
  let filt (g : ℝ → ℝ) := (Finset.range (2 ^ ℓ)).filter (fun b : ℕ =>
    R₁ / 2 ≤ ∑ j ∈ Finset.range ℓ, g ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ)))
  have hB_sub : B ⊆ filt g₁ ∪ filt g₂ ∪ filt g₃ ∪ filt g₄ := by
    intro b hb
    have hb_mem := Finset.mem_filter.mp hb
    have hrange := hb_mem.1
    set z : ℂ := ∑ j ∈ Finset.range ℓ, eChar ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ))
    have hz : R₁ ≤ ‖z‖ := hb_mem.2
    have hnorm := hz.trans (Complex.norm_le_abs_re_add_abs_im z)
    have hcases : R₁ / 2 ≤ z.re ∨ R₁ / 2 ≤ -z.re ∨ R₁ / 2 ≤ z.im ∨ R₁ / 2 ≤ -z.im := by
      by_contra! hnot
      rcases hnot with ⟨h1, h2, h3, h4⟩
      have hare : |z.re| < R₁ / 2 := abs_lt.mpr ⟨by linarith, h1⟩
      have haim : |z.im| < R₁ / 2 := abs_lt.mpr ⟨by linarith, h3⟩
      linarith
    have hre_sum : z.re = ∑ j ∈ Finset.range ℓ, (eChar ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ))).re :=
      Complex.re_sum _ _
    have him_sum : z.im = ∑ j ∈ Finset.range ℓ, (eChar ((2 : ℝ) ^ j * ((b : ℝ) / (2 : ℝ) ^ ℓ))).im :=
      Complex.im_sum _ _
    rcases hcases with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hrange, by simpa [g₁, hre_sum] using h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hrange, by simpa [g₂, Finset.sum_neg_distrib, hre_sum] using h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hrange, by simpa [g₃, him_sum] using h3⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hrange, by simpa [g₄, Finset.sum_neg_distrib, him_sum] using h4⟩)
  have hB_card : (B.card : ℝ) ≤ ((filt g₁).card : ℝ) + ((filt g₂).card : ℝ) +
      ((filt g₃).card : ℝ) + ((filt g₄).card : ℝ) := by
    have hnat : B.card ≤ (filt g₁).card + (filt g₂).card + (filt g₃).card + (filt g₄).card := by
      calc
        B.card ≤ (filt g₁ ∪ filt g₂ ∪ filt g₃ ∪ filt g₄).card := Finset.card_le_card hB_sub
        _ ≤ (filt g₁ ∪ filt g₂ ∪ filt g₃).card + (filt g₄).card := Finset.card_union_le _ _
        _ ≤ (filt g₁ ∪ filt g₂).card + (filt g₃).card + (filt g₄).card := by
          gcongr; exact Finset.card_union_le _ _
        _ ≤ (filt g₁).card + (filt g₂).card + (filt g₃).card + (filt g₄).card := by
          gcongr; exact Finset.card_union_le _ _
    exact_mod_cast hnat
  have hR₁half : 0 ≤ R₁ / 2 := by positivity
  have he_half (t : ℝ) : eChar (t + 2⁻¹) = -eChar t := by
    simpa [one_div] using eChar_half t
  have hc1 := card_dyadic_real_proj_ge_le g₁ (fun t => by simp [g₁, he_half])
    (fun t => (Complex.abs_re_le_norm _).trans_eq (norm_eChar t)) hℓ hR₁half
  have hc2 := card_dyadic_real_proj_ge_le g₂ (fun t => by simp [g₂, he_half])
    (fun t => by simpa [g₂, abs_neg] using (Complex.abs_re_le_norm (eChar t)).trans_eq (norm_eChar t)) hℓ hR₁half
  have hc3 := card_dyadic_real_proj_ge_le g₃ (fun t => by simp [g₃, he_half])
    (fun t => (Complex.abs_im_le_norm _).trans_eq (norm_eChar t)) hℓ hR₁half
  have hc4 := card_dyadic_real_proj_ge_le g₄ (fun t => by simp [g₄, he_half])
    (fun t => by simpa [g₄, abs_neg] using (Complex.abs_im_le_norm (eChar t)).trans_eq (norm_eChar t)) hℓ hR₁half
  have hB_exp : (B.card : ℝ) ≤ 4 * (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
    have hpow_eq : - (R₁ / 2) ^ 2 / (2 * (ℓ : ℝ)) = - R₁ ^ 2 / (8 * (ℓ : ℝ)) := by ring
    change (B.card : ℝ) ≤ _
    have hc1' : ((filt g₁).card : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
      simpa [filt, hpow_eq] using hc1
    have hc2' : ((filt g₂).card : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
      simpa [filt, hpow_eq] using hc2
    have hc3' : ((filt g₃).card : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
      simpa [filt, hpow_eq] using hc3
    have hc4' : ((filt g₄).card : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
      simpa [filt, hpow_eq] using hc4
    linarith
  have hA_real : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hA_le_2B
  calc
    (A.card : ℝ) ≤ 2 * (B.card : ℝ) := hA_real
    _ ≤ 2 * (4 * (2 : ℝ) ^ ℓ * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ)))) := by linarith
    _ = 4 * (2 : ℝ) ^ (ℓ + 1) * Real.exp (- R₁ ^ 2 / (8 * (ℓ : ℝ))) := by
      rw [pow_succ']
      ring

private theorem one_le_150_mul_exp_of_small {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (_hR0 : 0 ≤ R)
    (hRsmall : R ≤ 4 * Real.pi) {d : ℝ} (hd : 32 ≤ d) :
    1 ≤ 150 * Real.exp (- R ^ 2 / (d * (ℓ : ℝ))) := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hR_lt : R < 12.6 := by linarith
  have hR_sq : R ^ 2 < 158.76 := by nlinarith
  have hden : (32 : ℝ) ≤ d * (ℓ : ℝ) := by nlinarith
  have hexp_le : R ^ 2 / (d * (ℓ : ℝ)) ≤ 5 := by
    have h1 : R ^ 2 / (d * (ℓ : ℝ)) ≤ R ^ 2 / 32 :=
      div_le_div_of_nonneg_left (sq_nonneg R) (by norm_num) hden
    linarith
  have hexp5 : Real.exp 5 < 150 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
      have hmul := Real.exp_nat_mul 1 5
      rw [Nat.cast_ofNat, mul_one] at hmul
      exact hmul
    rw [hpow]
    have hpow_le : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [hpow_le, show (2.72 : ℝ) ^ 5 < 150 by norm_num]
  have hpos : 0 < Real.exp (- R ^ 2 / (d * (ℓ : ℝ))) := Real.exp_pos _
  have hinv : Real.exp (R ^ 2 / (d * (ℓ : ℝ))) ≤ 150 :=
    (Real.exp_le_exp.mpr hexp_le).trans hexp5.le
  calc
    1 = Real.exp (R ^ 2 / (d * (ℓ : ℝ))) * Real.exp (- R ^ 2 / (d * (ℓ : ℝ))) := by
      rw [← Real.exp_add]
      simp [neg_div]
    _ ≤ 150 * Real.exp (- R ^ 2 / (d * (ℓ : ℝ))) :=
      mul_le_mul_of_nonneg_right hinv hpos.le

/-- Continuous Lebesgue measure Gaussian tail bound for `dyadicExpSum ℓ` on `[0, 1)`. -/
theorem dyadicExpSum_gaussian_tail_measure_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ R ≤ ‖dyadicExpSum ℓ θ‖} ≤
      ENNReal.ofReal (150 * Real.exp (- R ^ 2 / (32 * (ℓ : ℝ)))) := by
  let A : Set ℝ := {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ R ≤ ‖dyadicExpSum ℓ θ‖}
  by_cases hbig : 4 * Real.pi ≤ R
  · let M : ℕ := 2 ^ (ℓ + 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    let J := fun m : ℕ => Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ))
    let S : Finset ℕ := (Finset.range M).filter (fun m : ℕ =>
      R / 2 ≤ ‖dyadicExpSum ℓ ((m : ℝ) / (M : ℝ))‖)
    have hcov : A ⊆ ⋃ m ∈ S, J m := by
      intro θ hθ
      have hθ01 : θ ∈ Set.Ico (0 : ℝ) 1 := hθ.1
      have hθR : R ≤ ‖dyadicExpSum ℓ θ‖ := hθ.2
      let m : ℕ := Nat.floor (θ * (M : ℝ))
      have hm_lt : m < M := by
        rw [Nat.floor_lt (mul_nonneg hθ01.1 hM_pos.le)]
        simpa using mul_lt_mul_of_pos_right hθ01.2 hM_pos
      have hm_le : (m : ℝ) ≤ θ * (M : ℝ) := Nat.floor_le (mul_nonneg hθ01.1 hM_pos.le)
      have hlt_succ : θ * (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (θ * (M : ℝ))
      have hθ_in_J : θ ∈ J m := ⟨(div_le_iff₀ hM_pos).2 hm_le, (lt_div_iff₀ hM_pos).2 hlt_succ⟩
      have hwidth : |θ - (m : ℝ) / (M : ℝ)| ≤ 1 / ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        change |θ - (m : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
        have hlo : 0 ≤ θ - (m : ℝ) / (M : ℝ) := sub_nonneg.mpr hθ_in_J.1
        have hhi : θ - (m : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
          have : θ < ((m : ℝ) + 1) / (M : ℝ) := hθ_in_J.2
          have : ((m : ℝ) + 1) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
          linarith
        rw [abs_of_nonneg hlo]
        exact hhi
      have hosc : ‖dyadicExpSum ℓ θ - dyadicExpSum ℓ ((m : ℝ) / (M : ℝ))‖ ≤ 2 * Real.pi :=
        dyadicExpSum_sub_norm_le_two_pi ℓ hwidth
      have htri := norm_sub_norm_le (dyadicExpSum ℓ θ) (dyadicExpSum ℓ ((m : ℝ) / (M : ℝ)))
      have hm_norm : R / 2 ≤ ‖dyadicExpSum ℓ ((m : ℝ) / (M : ℝ))‖ := by
        linarith
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_norm⟩, hθ_in_J⟩
    have hvol_le : MeasureTheory.volume A ≤ ∑ m ∈ S, MeasureTheory.volume (J m) :=
      (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le S J)
    have hJ_vol (m : ℕ) : MeasureTheory.volume (J m) = ENNReal.ofReal (1 / (M : ℝ)) := by
      dsimp [J]
      rw [Real.volume_Ico]
      congr 1
      ring
    have hsum_vol : ∑ m ∈ S, MeasureTheory.volume (J m) = ENNReal.ofReal ((S.card : ℝ) / (M : ℝ)) := by
      simp only [hJ_vol, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    have hgrid := card_dyadic_grid_large_norm_le hℓ (show 0 ≤ R / 2 by positivity)
    have hS_card : (S.card : ℝ) ≤ 4 * (M : ℝ) * Real.exp (- R ^ 2 / (32 * (ℓ : ℝ))) := by
      have hpow_eq : - (R / 2) ^ 2 / (8 * (ℓ : ℝ)) = - R ^ 2 / (32 * (ℓ : ℝ)) := by ring
      simpa [S, M, hpow_eq] using hgrid
    have hdiv_le : (S.card : ℝ) / (M : ℝ) ≤ 150 * Real.exp (- R ^ 2 / (32 * (ℓ : ℝ))) := by
      have h1 : (S.card : ℝ) / (M : ℝ) ≤ 4 * Real.exp (- R ^ 2 / (32 * (ℓ : ℝ))) := by
        rw [div_le_iff₀ hM_pos]
        simpa [mul_assoc, mul_comm, mul_left_comm] using hS_card
      have hexp_pos : 0 ≤ Real.exp (- R ^ 2 / (32 * (ℓ : ℝ))) := (Real.exp_pos _).le
      linarith
    exact (hvol_le.trans_eq hsum_vol).trans (ENNReal.ofReal_le_ofReal hdiv_le)
  · have hsmall : R ≤ 4 * Real.pi := le_of_not_ge hbig
    have hA_sub : A ⊆ Set.Ico (0 : ℝ) 1 := fun _ hθ => hθ.1
    have hvol_le : MeasureTheory.volume A ≤ ENNReal.ofReal 1 := by
      calc
        MeasureTheory.volume A ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
          MeasureTheory.measure_mono hA_sub
        _ = ENNReal.ofReal (1 - 0) := Real.volume_Ico
        _ = ENNReal.ofReal 1 := by simp
    exact hvol_le.trans (ENNReal.ofReal_le_ofReal (one_le_150_mul_exp_of_small hℓ hR hsmall le_rfl))


/-! ### Part 3: Single-Block Rational Shift Counting and Complete Odd-Modulus Assembly -/

private theorem marked_dyadic_cells_volume_le {ℓ : ℕ} (M_S : Finset ℕ)
    (_hsub : ∀ m ∈ M_S, m < 2 ^ (ℓ + 1)) {A : Set ℝ}
    (hcover : ∀ m ∈ M_S, Set.Ico ((m : ℝ) / ((2 ^ (ℓ + 1) : ℕ) : ℝ))
      (((m : ℝ) + 1) / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) ⊆ A) :
    ENNReal.ofReal ((M_S.card : ℝ) / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) ≤ MeasureTheory.volume A := by
  classical
  let M : ℕ := 2 ^ (ℓ + 1)
  have hM : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  let J := fun m : ℕ => Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ))
  have hdisj : (M_S : Set ℕ).PairwiseDisjoint J := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro t hti htj
    change (i : ℝ) / (M : ℝ) ≤ t ∧ t < ((i : ℝ) + 1) / (M : ℝ) at hti
    change (j : ℝ) / (M : ℝ) ≤ t ∧ t < ((j : ℝ) + 1) / (M : ℝ) at htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hdiv : ((i : ℝ) + 1) / (M : ℝ) ≤ (j : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hij1 hM.le
      linarith
    · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have hdiv : ((j : ℝ) + 1) / (M : ℝ) ≤ (i : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hji1 hM.le
      linarith
  have hvol_biUnion := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdisj
    (fun m _ => (measurableSet_Ico : MeasurableSet (J m)))
  have hJ_vol (m : ℕ) : MeasureTheory.volume (J m) = ENNReal.ofReal (1 / (M : ℝ)) := by
    dsimp [J]
    rw [Real.volume_Ico]
    congr 1
    ring
  have hA_sub : (⋃ m ∈ M_S, J m) ⊆ A := Set.iUnion₂_subset fun m hm => hcover m hm
  have hsum : ENNReal.ofReal ((M_S.card : ℝ) / (M : ℝ)) = ∑ m ∈ M_S, MeasureTheory.volume (J m) := by
    simp only [hJ_vol, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  exact hsum.trans_le (hvol_biUnion.symm.trans_le (MeasureTheory.measure_mono hA_sub))

/-- Single-block sparse large-value counting on `range q` whenever `4 * 2^ℓ ≤ q`. -/
theorem card_large_dyadicExpSum_single_block_le
    {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hq4 : 4 * 2 ^ ℓ ≤ q) {R : ℝ} (hR : 0 ≤ R) (β : ℝ) :
    (((Finset.range q).filter (fun a : ℕ =>
        R ≤ ‖dyadicExpSum ℓ ((a : ℝ) / (q : ℝ) + β)‖)).card : ℝ) ≤
      (450 : ℝ) * (q : ℝ) * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := by
  classical
  have hq_pos : 0 < q := by
    have : 0 < 4 * 2 ^ ℓ := by positivity
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let S := (Finset.range q).filter (fun a : ℕ =>
    R ≤ ‖dyadicExpSum ℓ ((a : ℝ) / (q : ℝ) + β)‖)
  by_cases hbig : 4 * Real.pi ≤ R
  · let M : ℕ := 2 ^ (ℓ + 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    have h2M_le_q : 2 * M ≤ q := by
      dsimp [M]
      rw [pow_succ']
      omega
    have h2M_le_qR : 2 * (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2M_le_q
    let cellIdx := fun a : ℕ => Nat.floor (Int.fract ((a : ℝ) / (q : ℝ) + β) * (M : ℝ))
    let M_S := S.image cellIdx
    have hcell_lt (a : ℕ) : cellIdx a < M := by
      dsimp [cellIdx]
      rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hM_pos.le)]
      exact (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hM_pos).trans_eq (one_mul _)
    have hcell_in_Ico (a : ℕ) :
        Int.fract ((a : ℝ) / (q : ℝ) + β) ∈
          Set.Ico ((cellIdx a : ℝ) / (M : ℝ)) (((cellIdx a : ℝ) + 1) / (M : ℝ)) := by
      have h0 : 0 ≤ Int.fract ((a : ℝ) / (q : ℝ) + β) * (M : ℝ) :=
        mul_nonneg (Int.fract_nonneg _) hM_pos.le
      exact ⟨(div_le_iff₀ hM_pos).2 (Nat.floor_le h0),
        (lt_div_iff₀ hM_pos).2 (Nat.lt_floor_add_one _)⟩
    let A : Set ℝ := {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ R / 2 ≤ ‖dyadicExpSum ℓ θ‖}
    have hcover : ∀ m ∈ M_S,
        Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ)) ⊆ A := by
      intro m hm
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hm
      have ha_mem := Finset.mem_filter.mp haS
      let xa : ℝ := Int.fract ((a : ℝ) / (q : ℝ) + β)
      have hxa_eq : dyadicExpSum ℓ xa = dyadicExpSum ℓ ((a : ℝ) / (q : ℝ) + β) := by
        refine dyadicExpSum_eq_of_int_sub ℓ (k := -⌊(a : ℝ) / (q : ℝ) + β⌋) ?_
        dsimp [xa]
        rw [← Int.self_sub_floor]
        push_cast
        ring
      have hxa_norm : R ≤ ‖dyadicExpSum ℓ xa‖ := by
        rw [hxa_eq]
        exact ha_mem.2
      have hxa_cell := hcell_in_Ico a
      have hm_lt : cellIdx a < M := hcell_lt a
      intro θ hθ
      have hθ01 : θ ∈ Set.Ico (0 : ℝ) 1 := by
        have h0 : (0 : ℝ) ≤ (cellIdx a : ℝ) / (M : ℝ) := by positivity
        have hm1 : (cellIdx a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm_lt
        have h1 : ((cellIdx a : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hm1
        exact ⟨h0.trans hθ.1, hθ.2.trans_le h1⟩
      have hwidth : |θ - xa| ≤ 1 / ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        change |θ - xa| ≤ 1 / (M : ℝ)
        have h1 : θ - xa ≤ ((cellIdx a : ℝ) + 1) / (M : ℝ) - (cellIdx a : ℝ) / (M : ℝ) :=
          sub_le_sub hθ.2.le hxa_cell.1
        have h2 : (cellIdx a : ℝ) / (M : ℝ) - ((cellIdx a : ℝ) + 1) / (M : ℝ) ≤ θ - xa :=
          sub_le_sub hθ.1 hxa_cell.2.le
        have heq1 : ((cellIdx a : ℝ) + 1) / (M : ℝ) - (cellIdx a : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          ring
        have heq2 : (cellIdx a : ℝ) / (M : ℝ) - ((cellIdx a : ℝ) + 1) / (M : ℝ) = -(1 / (M : ℝ)) := by
          ring
        rw [heq1] at h1
        rw [heq2] at h2
        exact abs_le.mpr ⟨h2, h1⟩
      have hosc : ‖dyadicExpSum ℓ θ - dyadicExpSum ℓ xa‖ ≤ 2 * Real.pi :=
        dyadicExpSum_sub_norm_le_two_pi ℓ hwidth
      have htri := norm_sub_norm_le (dyadicExpSum ℓ xa) (dyadicExpSum ℓ θ)
      rw [norm_sub_rev] at htri
      exact ⟨hθ01, by linarith⟩
    have hvol_M_S :
        ENNReal.ofReal ((M_S.card : ℝ) / (M : ℝ)) ≤
          ENNReal.ofReal (150 * Real.exp (- (R / 2) ^ 2 / (32 * (ℓ : ℝ)))) := by
      refine (marked_dyadic_cells_volume_le M_S ?_ hcover).trans ?_
      · intro m hm
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
        exact hcell_lt a
      · exact dyadicExpSum_gaussian_tail_measure_le hℓ (by positivity)
    have hM_S_ratio :
        (M_S.card : ℝ) / (M : ℝ) ≤ 150 * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := by
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_M_S
      have hpow_eq : - (R / 2) ^ 2 / (32 * (ℓ : ℝ)) = - R ^ 2 / (128 * (ℓ : ℝ)) := by ring
      simpa [hpow_eq] using hreal
    have hfiber (m : ℕ) :
        (S.filter (fun a => cellIdx a = m)).card ≤ 2 * (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1) := by
      let k₀ : ℤ := ⌊β⌋
      let F₁ := (Finset.range q).filter (fun a : ℕ =>
        (k₀ : ℝ) + (m : ℝ) / (M : ℝ) ≤ (a : ℝ) / (q : ℝ) + β ∧
        (a : ℝ) / (q : ℝ) + β < (k₀ : ℝ) + (m : ℝ) / (M : ℝ) + 1 / (M : ℝ))
      let F₂ := (Finset.range q).filter (fun a : ℕ =>
        ((k₀ + 1 : ℤ) : ℝ) + (m : ℝ) / (M : ℝ) ≤ (a : ℝ) / (q : ℝ) + β ∧
        (a : ℝ) / (q : ℝ) + β < ((k₀ + 1 : ℤ) : ℝ) + (m : ℝ) / (M : ℝ) + 1 / (M : ℝ))
      have hsubF : S.filter (fun a => cellIdx a = m) ⊆ F₁ ∪ F₂ := by
        intro a ha
        have haS := (Finset.mem_filter.mp ha).1
        have hcm := (Finset.mem_filter.mp ha).2
        have ha_range : a ∈ Finset.range q := (Finset.mem_filter.mp haS).1
        have ha_lt : a < q := Finset.mem_range.mp ha_range
        have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
        have ha_lt1 : (a : ℝ) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (by exact_mod_cast ha_lt)
        have hk₀_le : (k₀ : ℝ) ≤ β := Int.floor_le β
        have hβ_lt : β < (k₀ : ℝ) + 1 := Int.lt_floor_add_one β
        have hsum_lo : (k₀ : ℝ) ≤ (a : ℝ) / (q : ℝ) + β := by linarith
        have hsum_hi : (a : ℝ) / (q : ℝ) + β < (k₀ : ℝ) + 2 := by linarith
        have hfl_ge : k₀ ≤ ⌊(a : ℝ) / (q : ℝ) + β⌋ := Int.le_floor.mpr hsum_lo
        have hfl_lt : ⌊(a : ℝ) / (q : ℝ) + β⌋ < k₀ + 2 := by
          rw [Int.floor_lt]
          push_cast
          linarith
        have hcell := hcell_in_Ico a
        rw [hcm] at hcell
        have hfract_eq : (a : ℝ) / (q : ℝ) + β =
            (⌊(a : ℝ) / (q : ℝ) + β⌋ : ℝ) + Int.fract ((a : ℝ) / (q : ℝ) + β) :=
          (Int.floor_add_fract ((a : ℝ) / (q : ℝ) + β)).symm
        have hfl_cases : ⌊(a : ℝ) / (q : ℝ) + β⌋ = k₀ ∨ ⌊(a : ℝ) / (q : ℝ) + β⌋ = k₀ + 1 := by
          omega
        rcases hfl_cases with hfl0 | hfl1
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_range, ?_, ?_⟩)
          · rw [hfract_eq, hfl0]
            linarith [hcell.1]
          · rw [hfract_eq, hfl0]
            have : ((m : ℝ) + 1) / (M : ℝ) = (m : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by ring
            linarith [hcell.2]
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha_range, ?_, ?_⟩)
          · rw [hfract_eq, hfl1]
            push_cast
            linarith [hcell.1]
          · rw [hfract_eq, hfl1]
            push_cast
            have : ((m : ℝ) + 1) / (M : ℝ) = (m : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by ring
            linarith [hcell.2]
      have hF₁ := card_rationalShift_mem_Ico_le hq_pos ((k₀ : ℝ) + (m : ℝ) / (M : ℝ))
        (1 / (M : ℝ)) β (by positivity)
      have hF₂ := card_rationalShift_mem_Ico_le hq_pos (((k₀ + 1 : ℤ) : ℝ) + (m : ℝ) / (M : ℝ))
        (1 / (M : ℝ)) β (by positivity)
      calc
        (S.filter (fun a => cellIdx a = m)).card ≤ (F₁ ∪ F₂).card := Finset.card_le_card hsubF
        _ ≤ F₁.card + F₂.card := Finset.card_union_le _ _
        _ ≤ (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1) +
            (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1) := Nat.add_le_add hF₁ hF₂
        _ = 2 * (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1) := by omega
    have hS_le_fib : S.card ≤ ∑ m ∈ M_S, (S.filter (fun a => cellIdx a = m)).card := by
      have hcard_eq : S.card = ∑ m ∈ M_S, (S.filter (fun a => cellIdx a = m)).card :=
        Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem cellIdx ha)
      exact hcard_eq.le
    have hS_le_M_S :
        (S.card : ℝ) ≤ (M_S.card : ℝ) * (2 * ((Nat.floor ((q : ℝ) * (1 / (M : ℝ))) : ℝ) + 1)) := by
      have hnat : S.card ≤ M_S.card * (2 * (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1)) := by
        calc
          S.card ≤ ∑ m ∈ M_S, (S.filter (fun a => cellIdx a = m)).card := hS_le_fib
          _ ≤ ∑ _m ∈ M_S, 2 * (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1) :=
            Finset.sum_le_sum fun m _ => hfiber m
          _ = M_S.card * (2 * (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) + 1)) := by
            simp [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hfloor_le : 2 * ((Nat.floor ((q : ℝ) * (1 / (M : ℝ))) : ℝ) + 1) ≤ 3 * (q : ℝ) / (M : ℝ) := by
      have hfl : (Nat.floor ((q : ℝ) * (1 / (M : ℝ))) : ℝ) ≤ (q : ℝ) * (1 / (M : ℝ)) :=
        Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ (q : ℝ) / (2 * (M : ℝ)) := (one_le_div (by positivity)).2 h2M_le_qR
      have h2 : (q : ℝ) * (1 / (M : ℝ)) + 1 ≤ (q : ℝ) / (M : ℝ) + (q : ℝ) / (2 * (M : ℝ)) := by
        have : (q : ℝ) * (1 / (M : ℝ)) = (q : ℝ) / (M : ℝ) := by ring
        linarith
      have h3 : 2 * ((q : ℝ) / (M : ℝ) + (q : ℝ) / (2 * (M : ℝ))) = 3 * (q : ℝ) / (M : ℝ) := by ring
      linarith
    calc
      (S.card : ℝ) ≤ (M_S.card : ℝ) * (3 * (q : ℝ) / (M : ℝ)) :=
        hS_le_M_S.trans (mul_le_mul_of_nonneg_left hfloor_le (Nat.cast_nonneg _))
      _ = 3 * (q : ℝ) * ((M_S.card : ℝ) / (M : ℝ)) := by ring
      _ ≤ 3 * (q : ℝ) * (150 * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ)))) :=
        mul_le_mul_of_nonneg_left hM_S_ratio (by positivity)
      _ = 450 * (q : ℝ) * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := by ring
  · have hsmall : R ≤ 4 * Real.pi := le_of_not_ge hbig
    have hS_le_q : (S.card : ℝ) ≤ (q : ℝ) := by
      have hnat : S.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
      exact_mod_cast hnat
    have hexp_150 := one_le_150_mul_exp_of_small hℓ hR hsmall (d := 128) (by norm_num)
    have hexp_450 : 1 ≤ 450 * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := by
      have hpos : 0 < Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := Real.exp_pos _
      linarith
    calc
      (S.card : ℝ) ≤ (q : ℝ) * 1 := by linarith
      _ ≤ (q : ℝ) * (450 * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_450 hqR.le
      _ = 450 * (q : ℝ) * Real.exp (- R ^ 2 / (128 * (ℓ : ℝ))) := by ring

/-- Complete U2 odd-modulus large-value counting theorem (no exceptional moduli):
for every odd `q`, `1 ≤ ℓ`, `4 * 2^ℓ ≤ q`, `2 * ℓ ≤ L`, and `L - 2 * ℓ ≤ R / 2`,
`|{a ∈ (ZMod q)ˣ | R ≤ ‖G(L, a/q + β)‖}| ≤ 900 * q * exp(- R^2 / (2048 * ℓ))`. -/
theorem card_large_dyadicExpSum_odd_mod_le
    {q L ℓ : ℕ} [NeZero q] (hq : Odd q) (hℓ : 1 ≤ ℓ) (hq4 : 4 * 2 ^ ℓ ≤ q)
    (hsplit : 2 * ℓ ≤ L) {R : ℝ} (hR : 0 ≤ R) (htail : ((L - 2 * ℓ : ℕ) : ℝ) ≤ R / 2)
    (β : ℝ) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
        R ≤ ‖dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖)).card : ℝ) ≤
      (900 : ℝ) * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) := by
  classical
  let S₀ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
    R ≤ ‖dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖)
  let A₁ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
    R / 4 ≤ ‖dyadicExpSum ℓ ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖)
  let A₂ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
    R / 4 ≤ ‖dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β))‖)
  have hsub : S₀ ⊆ A₁ ∪ A₂ := by
    intro a ha
    have haR : R ≤ ‖dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖ :=
      (Finset.mem_filter.mp ha).2
    let α : ℝ := (((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β
    have hsp := dyadicExpSum_two_block_split hsplit α
    have htl := dyadicExpSum_tail_norm_le hsplit α
    have hnorm : ‖dyadicExpSum L α‖ ≤
        ‖dyadicExpSum ℓ α‖ + ‖dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α)‖ + ((L - 2 * ℓ : ℕ) : ℝ) := by
      calc
        ‖dyadicExpSum L α‖
            = ‖dyadicExpSum ℓ α + dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α) +
                ∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)‖ := by rw [hsp]
        _ ≤ ‖dyadicExpSum ℓ α + dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α)‖ +
              ‖∑ u ∈ Finset.Ico (2 * ℓ) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * α)‖ :=
            norm_add_le _ _
        _ ≤ (‖dyadicExpSum ℓ α‖ + ‖dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α)‖) +
              ((L - 2 * ℓ : ℕ) : ℝ) :=
            add_le_add (norm_add_le _ _) htl
    have hcases : R / 4 ≤ ‖dyadicExpSum ℓ α‖ ∨
        R / 4 ≤ ‖dyadicExpSum ℓ (((2 ^ ℓ : ℕ) : ℝ) * α)‖ := by
      by_contra! hnot
      rcases hnot with ⟨h1, h2⟩
      change R ≤ ‖dyadicExpSum L α‖ at haR
      linarith
    rcases hcases with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have units_val_card_le (β' : ℝ) :
      (((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
          R / 4 ≤ ‖dyadicExpSum ℓ ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β')‖)).card : ℝ) ≤
        450 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) := by
    have hnat :
        ((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
          R / 4 ≤ ‖dyadicExpSum ℓ ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β')‖)).card ≤
          ((Finset.range q).filter (fun n : ℕ =>
            R / 4 ≤ ‖dyadicExpSum ℓ ((n : ℝ) / (q : ℝ) + β')‖)).card := by
      refine Finset.card_le_card_of_injOn (fun a : (ZMod q)ˣ => (a : ZMod q).val) ?_ ?_
      · intro a ha
        have ha_mem := (Finset.mem_filter.mp ha).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ha_mem⟩)
      · intro a₁ _ a₂ _ heq
        exact Units.ext (ZMod.val_injective q heq)
    have hreal : ((((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
        R / 4 ≤ ‖dyadicExpSum ℓ ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β')‖)).card : ℝ)) ≤
        (((Finset.range q).filter (fun n : ℕ =>
          R / 4 ≤ ‖dyadicExpSum ℓ ((n : ℝ) / (q : ℝ) + β')‖)).card : ℝ) := by
      exact_mod_cast hnat
    have hsingle := card_large_dyadicExpSum_single_block_le hℓ hq4 (R := R / 4) (by positivity) β'
    have hpow_eq : - (R / 4) ^ 2 / (128 * (ℓ : ℝ)) = - R ^ 2 / (2048 * (ℓ : ℝ)) := by ring
    rw [hpow_eq] at hsingle
    exact hreal.trans hsingle
  have hA₁ : (A₁.card : ℝ) ≤ 450 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) :=
    units_val_card_le β
  have hA₂_eq :
      A₂.card = ((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
        R / 4 ≤ ‖dyadicExpSum ℓ ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) +
          ((2 ^ ℓ : ℕ) : ℝ) * β)‖)).card := by
    have hshift :
        A₂ = (Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
          R / 4 ≤ ‖dyadicExpSum ℓ
            ((((((oddTwoPowUnit hq ℓ * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) +
              ((2 ^ ℓ : ℕ) : ℝ) * β)‖) := by
      ext a
      simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dyadicExpSum_odd_mul_two_pow_shift hq ℓ ℓ a β]
    rw [hshift]
    exact card_units_filter_mul_two_pow_eq hq ℓ (fun b : (ZMod q)ˣ =>
      R / 4 ≤ ‖dyadicExpSum ℓ ((((b : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + ((2 ^ ℓ : ℕ) : ℝ) * β)‖)
  have hA₂ : (A₂.card : ℝ) ≤ 450 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) := by
    rw [hA₂_eq]
    exact units_val_card_le (((2 ^ ℓ : ℕ) : ℝ) * β)
  have hS₀ : (S₀.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
    have hnat : S₀.card ≤ A₁.card + A₂.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  calc
    (S₀.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := hS₀
    _ ≤ 450 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) +
        450 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) := add_le_add hA₁ hA₂
    _ = 900 * (q : ℝ) * Real.exp (- R ^ 2 / (2048 * (ℓ : ℝ))) := by ring

/-- Parameterized `t √L` corollary of `card_large_dyadicExpSum_odd_mod_le` when `L ≤ 2 * ℓ + 1`. -/
theorem card_large_dyadicExpSum_odd_mod_sqrt_le
    {q L ℓ : ℕ} [NeZero q] (hq : Odd q) (hℓ : 1 ≤ ℓ) (hq4 : 4 * 2 ^ ℓ ≤ q)
    (hsplit : 2 * ℓ ≤ L) (hup : L ≤ 2 * ℓ + 1)
    {t : ℝ} (ht : 0 ≤ t) (ht_tail : 2 ≤ t * Real.sqrt (L : ℝ)) (β : ℝ) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
        t * Real.sqrt (L : ℝ) ≤
          ‖dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖)).card : ℝ) ≤
      (900 : ℝ) * (q : ℝ) * Real.exp (- t ^ 2 / 1024) := by
  have htail : ((L - 2 * ℓ : ℕ) : ℝ) ≤ t * Real.sqrt (L : ℝ) / 2 := by
    have hnat : L - 2 * ℓ ≤ 1 := by omega
    have hr : ((L - 2 * ℓ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hnat
    linarith
  have hmain := card_large_dyadicExpSum_odd_mod_le hq hℓ hq4 hsplit
    (mul_nonneg ht (Real.sqrt_nonneg _)) htail β
  have hsq : (t * Real.sqrt (L : ℝ)) ^ 2 = t ^ 2 * (L : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hL_ge : 2 * (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsplit
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hexp :
      Real.exp (- (t * Real.sqrt (L : ℝ)) ^ 2 / (2048 * (ℓ : ℝ))) ≤ Real.exp (- t ^ 2 / 1024) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hsq]
    have hdiv : t ^ 2 / 1024 ≤ t ^ 2 * (L : ℝ) / (2048 * (ℓ : ℝ)) := by
      have h1 : t ^ 2 * (2 * (ℓ : ℝ)) ≤ t ^ 2 * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_ge (sq_nonneg t)
      have h2 : t ^ 2 * (2 * (ℓ : ℝ)) / (2048 * (ℓ : ℝ)) ≤
          t ^ 2 * (L : ℝ) / (2048 * (ℓ : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : t ^ 2 * (2 * (ℓ : ℝ)) / (2048 * (ℓ : ℝ)) = t ^ 2 / 1024 := by
        field_simp [hℓpos.ne']
        ring
      linarith
    rw [neg_div, neg_div]
    linarith
  calc
    (((Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
        t * Real.sqrt (L : ℝ) ≤
          ‖dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖)).card : ℝ)
        ≤ 900 * (q : ℝ) * Real.exp (- (t * Real.sqrt (L : ℝ)) ^ 2 / (2048 * (ℓ : ℝ))) := hmain
    _ ≤ 900 * (q : ℝ) * Real.exp (- t ^ 2 / 1024) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)


/-! ### Part 4: ×2 Orbit Retention Inequalities -/

/-- General real-frequency orbit retention inequality for `dyadicExpSum L`:
`‖G(L, 2^k x + β) - G(L, x + β)‖ ≤ 2 * k + 4 * π * 2^L * |β|`.
Note: `dyadicExpSum L` sums `e(2^(u+1) α)` for `u ∈ [0, L)`, so the total geometric weight is
`∑_{u < L} 2^(u+1) = 2^(L+1) - 2 ≤ 2 * 2^L`, giving `4 * π * 2^L * |β|` for general `k`
(and `2 + 2 * π * 2^L * |β|` for `k = 1`, see `dyadicExpSum_orbit_retention_step_one`). -/
theorem dyadicExpSum_orbit_retention_real (L k : ℕ) (x β : ℝ) :
    ‖dyadicExpSum L (((2 ^ k : ℕ) : ℝ) * x + β) - dyadicExpSum L (x + β)‖ ≤
      2 * (k : ℝ) + 4 * Real.pi * (2 : ℝ) ^ L * |β| := by
  by_cases hkL : L ≤ k
  · have h1 : ‖dyadicExpSum L (((2 ^ k : ℕ) : ℝ) * x + β)‖ ≤ (L : ℝ) := by
      unfold dyadicExpSum
      calc
        ‖∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))‖
            ≤ ∑ u ∈ Finset.range L, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))‖ :=
              norm_sum_le _ _
        _ = ∑ _u ∈ Finset.range L, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _
        _ = (L : ℝ) := by simp
    have h2 : ‖dyadicExpSum L (x + β)‖ ≤ (L : ℝ) := by
      unfold dyadicExpSum
      calc
        ‖∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖
            ≤ ∑ u ∈ Finset.range L, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖ := norm_sum_le _ _
        _ = ∑ _u ∈ Finset.range L, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _
        _ = (L : ℝ) := by simp
    have hL_le : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkL
    have hβ : 0 ≤ 4 * Real.pi * (2 : ℝ) ^ L * |β| := by positivity
    calc
      ‖dyadicExpSum L (((2 ^ k : ℕ) : ℝ) * x + β) - dyadicExpSum L (x + β)‖
          ≤ ‖dyadicExpSum L (((2 ^ k : ℕ) : ℝ) * x + β)‖ + ‖dyadicExpSum L (x + β)‖ :=
            norm_sub_le _ _
      _ ≤ (L : ℝ) + (L : ℝ) := add_le_add h1 h2
      _ ≤ 2 * (k : ℝ) + 4 * Real.pi * (2 : ℝ) ^ L * |β| := by linarith
  · have hlt : k < L := lt_of_not_ge hkL
    have hk_le : k ≤ L := hlt.le
    have hLk_le : L - k ≤ L := Nat.sub_le L k
    unfold dyadicExpSum
    have hs1 :
        ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β)) =
          (∑ u ∈ Finset.range (L - k),
            eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))) +
          (∑ u ∈ Finset.Ico (L - k) L,
            eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))) :=
      (Finset.sum_range_add_sum_Ico _ hLk_le).symm
    have hs2 :
        ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β)) =
          (∑ u ∈ Finset.range k, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))) +
          (∑ u ∈ Finset.Ico k L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))) :=
      (Finset.sum_range_add_sum_Ico _ hk_le).symm
    have hshift_ico :
        ∑ u ∈ Finset.Ico k L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β)) =
          ∑ u ∈ Finset.range (L - k), eChar (((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β)) := by
      refine Finset.sum_bij (fun v _ => v - k) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_Ico] at hv
        rw [Finset.mem_range]
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_Ico] at hv₁ hv₂
        omega
      · intro u hu
        rw [Finset.mem_range] at hu
        refine ⟨u + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        rw [Finset.mem_Ico] at hv
        refine congrArg (fun n => eChar (((2 ^ (n + 1) : ℕ) : ℝ) * (x + β))) (by omega)
    have hdiff_mid :
        ‖(∑ u ∈ Finset.range (L - k),
            eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))) -
          (∑ u ∈ Finset.range (L - k),
            eChar (((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β)))‖ ≤
          4 * Real.pi * (2 : ℝ) ^ L * |β| := by
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ u ∈ Finset.range (L - k),
            (eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β)) -
              eChar (((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β)))‖
            ≤ ∑ u ∈ Finset.range (L - k),
                ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β)) -
                  eChar (((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.range (L - k),
              2 * Real.pi * ((2 ^ (u + k + 1) : ℕ) : ℝ) * |β| := by
            refine Finset.sum_le_sum fun u _ => ?_
            refine (norm_eChar_sub_le _ _).trans ?_
            have hphase_eq :
                ((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β) -
                  ((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β) =
                  (((2 ^ (u + 1) : ℕ) : ℝ) - ((2 ^ (u + k + 1) : ℕ) : ℝ)) * β := by
              rw [show u + k + 1 = (u + 1) + k by omega, pow_add]
              push_cast
              ring
            rw [hphase_eq, abs_mul]
            have hcoef :
                |((2 ^ (u + 1) : ℕ) : ℝ) - ((2 ^ (u + k + 1) : ℕ) : ℝ)| ≤
                  ((2 ^ (u + k + 1) : ℕ) : ℝ) := by
              have hle : ((2 ^ (u + 1) : ℕ) : ℝ) ≤ ((2 ^ (u + k + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
              have h0 : (0 : ℝ) ≤ ((2 ^ (u + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
              rw [abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith
            have h2pi : 0 ≤ 2 * Real.pi := by positivity
            calc
              2 * Real.pi * (|((2 ^ (u + 1) : ℕ) : ℝ) - ((2 ^ (u + k + 1) : ℕ) : ℝ)| * |β|)
                  ≤ 2 * Real.pi * (((2 ^ (u + k + 1) : ℕ) : ℝ) * |β|) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) h2pi
              _ = 2 * Real.pi * ((2 ^ (u + k + 1) : ℕ) : ℝ) * |β| := by ring
        _ = ∑ v ∈ Finset.Ico k L, 2 * Real.pi * ((2 ^ (v + 1) : ℕ) : ℝ) * |β| := by
            refine Finset.sum_bij (fun u _ => u + k) ?_ ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_range] at hu
              rw [Finset.mem_Ico]
              omega
            · intro u₁ _ u₂ _ heq
              omega
            · intro v hv
              rw [Finset.mem_Ico] at hv
              refine ⟨v - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro u _
              rfl
        _ ≤ ∑ v ∈ Finset.range L, 2 * Real.pi * ((2 ^ (v + 1) : ℕ) : ℝ) * |β| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro v hv
            rw [Finset.mem_Ico] at hv
            exact Finset.mem_range.mpr hv.2
        _ = 2 * Real.pi * |β| * ∑ v ∈ Finset.range L, ((2 ^ (v + 1) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
        _ = 2 * Real.pi * |β| * ((2 : ℝ) ^ (L + 1) - 2) := by
            rw [sum_two_pow_succ_eq]
        _ ≤ 4 * Real.pi * (2 : ℝ) ^ L * |β| := by
            have hpow : (2 : ℝ) ^ (L + 1) - 2 ≤ 2 * (2 : ℝ) ^ L := by
              rw [pow_succ']
              linarith
            have h2piβ : 0 ≤ 2 * Real.pi * |β| := by positivity
            calc
              2 * Real.pi * |β| * ((2 : ℝ) ^ (L + 1) - 2)
                  ≤ 2 * Real.pi * |β| * (2 * (2 : ℝ) ^ L) := mul_le_mul_of_nonneg_left hpow h2piβ
              _ = 4 * Real.pi * (2 : ℝ) ^ L * |β| := by ring
    have htail1 :
        ‖∑ u ∈ Finset.Ico (L - k) L,
            eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))‖ ≤ (k : ℝ) := by
      calc
        ‖∑ u ∈ Finset.Ico (L - k) L,
            eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))‖
            ≤ ∑ u ∈ Finset.Ico (L - k) L,
                ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))‖ := norm_sum_le _ _
        _ = ∑ _u ∈ Finset.Ico (L - k) L, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _
        _ = ((L - (L - k) : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ = (k : ℝ) := by
            have hsub : L - (L - k) = k := by omega
            rw [hsub]
    have htail2 :
        ‖∑ u ∈ Finset.range k, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖ ≤ (k : ℝ) := by
      calc
        ‖∑ u ∈ Finset.range k, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖
            ≤ ∑ u ∈ Finset.range k, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖ := norm_sum_le _ _
        _ = ∑ _u ∈ Finset.range k, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _
        _ = (k : ℝ) := by simp
    rw [hs1, hs2, hshift_ico]
    set M₁ := ∑ u ∈ Finset.range (L - k),
      eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))
    set T₁ := ∑ u ∈ Finset.Ico (L - k) L,
      eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * x + β))
    set T₂ := ∑ u ∈ Finset.range k, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))
    set M₂ := ∑ u ∈ Finset.range (L - k), eChar (((2 ^ (u + k + 1) : ℕ) : ℝ) * (x + β))
    have hrearr : (M₁ + T₁) - (T₂ + M₂) = (M₁ - M₂) + T₁ - T₂ := by ring
    rw [hrearr]
    calc
      ‖(M₁ - M₂) + T₁ - T₂‖ ≤ ‖(M₁ - M₂) + T₁‖ + ‖T₂‖ := norm_sub_le _ _
      _ ≤ (‖M₁ - M₂‖ + ‖T₁‖) + ‖T₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (4 * Real.pi * (2 : ℝ) ^ L * |β| + (k : ℝ)) + (k : ℝ) :=
          add_le_add (add_le_add hdiff_mid htail1) htail2
      _ = 2 * (k : ℝ) + 4 * Real.pi * (2 : ℝ) ^ L * |β| := by ring

/-- One-step (`k = 1`) sharp orbit retention inequality with exact `2 + 2π * 2^L * |β|` bound. -/
theorem dyadicExpSum_orbit_retention_step_one (L : ℕ) (x β : ℝ) :
    ‖dyadicExpSum L (2 * x + β) - dyadicExpSum L (x + β)‖ ≤
      2 + 2 * Real.pi * (2 : ℝ) ^ L * |β| := by
  by_cases hL0 : L = 0
  · subst hL0
    simp [dyadicExpSum]
    positivity
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hL_le : L - 1 ≤ L := Nat.sub_le L 1
    unfold dyadicExpSum
    have hs1 :
        ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β)) =
          (∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))) +
          (∑ u ∈ Finset.Ico (L - 1) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))) :=
      (Finset.sum_range_add_sum_Ico _ hL_le).symm
    have hs2 :
        ∑ u ∈ Finset.range L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β)) =
          (∑ u ∈ Finset.range 1, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))) +
          (∑ u ∈ Finset.Ico 1 L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))) :=
      (Finset.sum_range_add_sum_Ico _ hL1).symm
    have hshift_ico :
        ∑ u ∈ Finset.Ico 1 L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β)) =
          ∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 2) : ℕ) : ℝ) * (x + β)) := by
      refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
      · intro v hv; rw [Finset.mem_Ico] at hv; rw [Finset.mem_range]; omega
      · intro v₁ hv₁ v₂ hv₂ heq; rw [Finset.mem_Ico] at hv₁ hv₂; omega
      · intro u hu; rw [Finset.mem_range] at hu; refine ⟨u + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        rw [Finset.mem_Ico] at hv
        refine congrArg (fun n => eChar (((2 ^ (n + 1) : ℕ) : ℝ) * (x + β))) (by omega)
    have hdiff_mid :
        ‖(∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))) -
          (∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 2) : ℕ) : ℝ) * (x + β)))‖ ≤
          2 * Real.pi * (2 : ℝ) ^ L * |β| := by
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ u ∈ Finset.range (L - 1),
            (eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β)) -
              eChar (((2 ^ (u + 2) : ℕ) : ℝ) * (x + β)))‖
            ≤ ∑ u ∈ Finset.range (L - 1),
                ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β)) -
                  eChar (((2 ^ (u + 2) : ℕ) : ℝ) * (x + β))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.range (L - 1), 2 * Real.pi * ((2 ^ (u + 1) : ℕ) : ℝ) * |β| := by
            refine Finset.sum_le_sum fun u _ => ?_
            refine (norm_eChar_sub_le _ _).trans ?_
            have hphase_eq :
                ((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β) - ((2 ^ (u + 2) : ℕ) : ℝ) * (x + β) =
                  -(((2 ^ (u + 1) : ℕ) : ℝ)) * β := by
              rw [show u + 2 = (u + 1) + 1 by omega, pow_succ]
              push_cast
              ring
            rw [hphase_eq, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            exact le_of_eq (by ring)
        _ = 2 * Real.pi * |β| * ∑ u ∈ Finset.range (L - 1), ((2 ^ (u + 1) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = 2 * Real.pi * |β| * ((2 : ℝ) ^ L - 2) := by
            rw [sum_two_pow_succ_eq, show (L - 1) + 1 = L by omega]
        _ ≤ 2 * Real.pi * (2 : ℝ) ^ L * |β| := by
            have hpow : (2 : ℝ) ^ L - 2 ≤ (2 : ℝ) ^ L := by linarith
            have h2piβ : 0 ≤ 2 * Real.pi * |β| := by positivity
            calc
              2 * Real.pi * |β| * ((2 : ℝ) ^ L - 2)
                  ≤ 2 * Real.pi * |β| * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_left hpow h2piβ
              _ = 2 * Real.pi * (2 : ℝ) ^ L * |β| := by ring
    have htail1 :
        ‖∑ u ∈ Finset.Ico (L - 1) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))‖ ≤ 1 := by
      calc
        ‖∑ u ∈ Finset.Ico (L - 1) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))‖
            ≤ ∑ u ∈ Finset.Ico (L - 1) L, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))‖ :=
              norm_sum_le _ _
        _ = ∑ _u ∈ Finset.Ico (L - 1) L, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_eChar _
        _ = ((L - (L - 1) : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ = 1 := by
            have hsub : L - (L - 1) = 1 := by omega
            rw [hsub, Nat.cast_one]
    have htail2 :
        ‖∑ u ∈ Finset.range 1, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))‖ ≤ 1 := by
      simp [norm_eChar]
    rw [hs1, hs2, hshift_ico]
    set M₁ := ∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))
    set T₁ := ∑ u ∈ Finset.Ico (L - 1) L, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (2 * x + β))
    set T₂ := ∑ u ∈ Finset.range 1, eChar (((2 ^ (u + 1) : ℕ) : ℝ) * (x + β))
    set M₂ := ∑ u ∈ Finset.range (L - 1), eChar (((2 ^ (u + 2) : ℕ) : ℝ) * (x + β))
    have hrearr : (M₁ + T₁) - (T₂ + M₂) = (M₁ - M₂) + T₁ - T₂ := by ring
    rw [hrearr]
    calc
      ‖(M₁ - M₂) + T₁ - T₂‖ ≤ ‖(M₁ - M₂) + T₁‖ + ‖T₂‖ := norm_sub_le _ _
      _ ≤ (‖M₁ - M₂‖ + ‖T₁‖) + ‖T₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * Real.pi * (2 : ℝ) ^ L * |β| + 1) + 1 :=
          add_le_add (add_le_add hdiff_mid htail1) htail2
      _ = 2 + 2 * Real.pi * (2 : ℝ) ^ L * |β| := by ring

/-- Odd-modulus `(ZMod q)ˣ` orbit retention inequality for `a ↦ 2^k * a`. -/
theorem dyadicExpSum_orbit_retention {q : ℕ} [NeZero q] (hq : Odd q) (L k : ℕ)
    (a : (ZMod q)ˣ) (β : ℝ) :
    ‖dyadicExpSum L
        ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β) -
        dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖ ≤
      2 * (k : ℝ) + 4 * Real.pi * (2 : ℝ) ^ L * |β| := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod :
      (((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) ≡
        (2 ^ k) * ((a : ZMod q).val : ℕ) [MOD q] := by
    have hz : ((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
        (((2 ^ k) * ((a : ZMod q).val : ℕ) : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]
      push_cast
      rw [oddTwoPowUnit_val_cast, ZMod.natCast_zmod_val]
      push_cast
      rfl
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mp hz
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      ((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) -
        ((2 ^ k * ((a : ZMod q).val : ℕ) : ℕ) : ℤ) = (q : ℤ) * m := by
    have hz : ((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
        (((2 ^ k * ((a : ZMod q).val : ℕ) : ℕ) : ZMod q)) := (ZMod.natCast_eq_natCast_iff _ _ q).2 hmod
    have hsub : ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) -
        ((2 ^ k * ((a : ZMod q).val : ℕ) : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hz, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub
  have hmR :
      ((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) -
        ((2 ^ k : ℕ) : ℝ) * (((a : ZMod q).val : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hm
    push_cast at this ⊢
    exact this
  have hshift_eq :
      dyadicExpSum L
        ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β) =
        dyadicExpSum L (((2 ^ k : ℕ) : ℝ) * ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β) := by
    refine dyadicExpSum_eq_of_int_sub L (k := m) ?_
    calc
      ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β) -
          (((2 ^ k : ℕ) : ℝ) * ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β)
          = ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) -
              ((2 ^ k : ℕ) : ℝ) * (((a : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) := by ring
      _ = ((q : ℝ) * (m : ℝ)) / (q : ℝ) := by rw [hmR]
      _ = (m : ℝ) := by field_simp [hq0]
  rw [hshift_eq]
  exact dyadicExpSum_orbit_retention_real L k ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) β

end GoldbachCircleToolkit.DyadicExpSumOrbitCounting
