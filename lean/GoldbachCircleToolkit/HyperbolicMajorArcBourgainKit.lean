/-
Copyright (c) 2026 han-gong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Hyperbolic Major-Arc Weighted Kernel,
Bourgain Critical `p = 3` Large-Values, Complete-Interval Cubic Weyl Envelope,
and Odd/Even Grid Max-Sampling Continuous-to-Discrete `L^6` Bridge Toolkit.

Contents:
  - Section 1: Elementary `TT*` large-values duality (`tt_star_bound`) and
    hyperbolic major-arc clique bound (`hyperbolic_major_arc_clique_bound`).
  - Section 2: Complete-interval cubic Weyl bound (`cubic_weyl_twice_diff`,
    `linCap_rational_sum_bound`, `cubic_weyl_fourth_pow`,
    `cubic_weyl_outside_hypArc`, `cubic_weyl_minor_arc`).
  - Section 3: Fejér-smoothed separated large sieve on hyperbolic major arcs
    (`hyperbolic_major_arc_edge_bound`, `hyperbolic_major_arc_edge_bound_eps`),
    general `γ ∈ (0, 1)` weighted major-arc kernel (`weighted_major_arc_kernel_general`),
    Bourgain critical `γ = 1/3` kernel (`weighted_major_arc_kernel_cubic`,
    `weighted_major_arc_kernel_cubic_small_set`, `weighted_major_arc_kernel_cubic_eps`),
    and Bourgain critical `L^6` large-values estimate (`tt_star_bourgain_large_values`).
  - Section 4: Global pointwise cubic Weyl hyperbolic envelope
    (`cubic_weyl_hypArcWeight_envelope`) and unconditional `TT*` Weyl large-values
    estimate (`tt_star_weyl_large_values`).
  - Section 5: Odd/even grid maximum sampling continuous-to-discrete `L^6` bridge
    (`odd_even_grid_max_sampling`, `dyadic_l6_sum_le`,
    `continuous_high_amp_l6_bridge`, `continuous_high_amp_bourgain_z5`,
    `continuous_high_amp_bourgain_z5_eps`).

Depends ONLY on Mathlib and `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit`
(zero external axioms; strictly `[propext, Classical.choice, Quot.sound]`).
-/
import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit

namespace GoldbachCircleToolkit.HyperbolicMajorArcBourgain

open Finset

/-! ## Preliminaries: Phase Exponential and Divisor Subpolynomial Helpers -/

/-- Additive character phase `e(t · φ(n)) = exp(2π i · φ(n) · t)`. -/
noncomputable def phaseExp {α : Type*} (φ : α → ℤ) (t : ℝ) (n : α) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((φ n : ℤ) : ℂ) * (t : ℂ))

/-- Integer polynomial evaluation phase `n ↦ P.eval (n : ℤ)`. -/
def evalPhase (P : Polynomial ℤ) (n : ℕ) : ℤ := P.eval (n : ℤ)

private theorem cubic_leading_ne_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) :
    P.coeff 3 ≠ 0 := by
  rw [← hP, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)

private theorem divisor_sq_cube_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ D : ℤ, D.natAbs ≤ 1 * M ^ 3 →
      (2 * (D.natAbs.divisors.card : ℝ)) ^ 2 ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C₀, hC₀, hbd⟩ := GoldbachCircleToolkit.divisor_card_pow_le_rpow
    (m := 2) (δ := ε / 3) (by decide) (by positivity)
  refine ⟨4 * C₀, by positivity, fun M hM D hD => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  by_cases hD0 : D.natAbs = 0
  · simp [hD0]
    positivity
  · have hD1 : 1 ≤ D.natAbs := Nat.pos_of_ne_zero hD0
    have hDle : D.natAbs ≤ M ^ 3 := by simpa using hD
    have h1 : (D.natAbs.divisors.card : ℝ) ^ 2 ≤ C₀ * (D.natAbs : ℝ) ^ (ε / 3) := hbd D.natAbs hD1
    have h2 : (D.natAbs : ℝ) ^ (ε / 3) ≤ ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hDle) (by positivity)
    have h3 : ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (M : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      congr 1
      norm_num
      ring
    have h4 : (2 * (D.natAbs.divisors.card : ℝ)) ^ 2 = 4 * (D.natAbs.divisors.card : ℝ) ^ 2 := by
      ring
    rw [h4]
    calc
      4 * (D.natAbs.divisors.card : ℝ) ^ 2 ≤ 4 * (C₀ * (D.natAbs : ℝ) ^ (ε / 3)) := by gcongr
      _ ≤ 4 * (C₀ * ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3)) := by gcongr
      _ = 4 * C₀ * (M : ℝ) ^ ε := by rw [h3]; ring

/-!
## Part 2: TT* large-values inequality
-/

theorem tt_star_bound (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (R : Finset ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlarge : ∀ α ∈ R, lam ≤ ‖∑ n ∈ A, phaseExp (evalPhase P) α n‖) :
    (R.card : ℝ) ^ 2 * lam ^ 2 ≤
      (A.card : ℝ) * ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) (α - β) n‖ := by
  classical
  let φ := evalPhase P
  let K : ℝ → ℂ := fun t => ∑ n ∈ A, phaseExp φ t n
  let c : ℝ → ℂ := fun α => if K α = 0 then 0 else (starRingEnd ℂ (K α)) / (‖K α‖ : ℂ)
  have hc_norm (α : ℝ) : ‖c α‖ ≤ 1 := by
    unfold c
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul (α : ℝ) : c α * K α = (‖K α‖ : ℂ) := by
    unfold c
    split_ifs with h0
    · simp [h0]
    · have hne : (‖K α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hne]
      ring
  have hsum_ge : (R.card : ℝ) * lam ≤ ‖∑ n ∈ A, ∑ α ∈ R, c α * phaseExp φ α n‖ := by
    have hre : (R.card : ℝ) * lam ≤ ∑ α ∈ R, ‖K α‖ := by
      calc
        (R.card : ℝ) * lam = ∑ _α ∈ R, lam := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ α ∈ R, ‖K α‖ := sum_le_sum hlarge
    have heq : ((∑ α ∈ R, ‖K α‖ : ℝ) : ℂ) = ∑ n ∈ A, ∑ α ∈ R, c α * phaseExp φ α n := by
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum]
      exact (hc_mul α).symm
    have hnorm : ‖∑ n ∈ A, ∑ α ∈ R, c α * phaseExp φ α n‖ = ∑ α ∈ R, ‖K α‖ := by
      rw [← heq, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    linarith
  have hcs : ((R.card : ℝ) * lam) ^ 2 ≤
      (A.card : ℝ) * ∑ n ∈ A, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 := by
    have htri : ‖∑ n ∈ A, ∑ α ∈ R, c α * phaseExp φ α n‖ ≤ ∑ n ∈ A, ‖∑ α ∈ R, c α * phaseExp φ α n‖ :=
      norm_sum_le _ _
    have hsq := pow_le_pow_left₀ (by positivity) (hsum_ge.trans htri) 2
    have hcs0 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun n => ‖∑ α ∈ R, c α * phaseExp φ α n‖)
    exact hsq.trans hcs0
  have hsub : ∑ n ∈ A, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 ≤
      ∑ n ∈ Icc 1 M, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have hexpand :
      ((∑ n ∈ Icc 1 M, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 : ℝ) : ℂ) =
        ∑ α ∈ R, ∑ β ∈ R, c α * (starRingEnd ℂ (c β)) * ∑ n ∈ Icc 1 M, phaseExp φ (α - β) n := by
    have hterm (n : ℕ) :
        ((‖∑ α ∈ R, c α * phaseExp φ α n‖ : ℂ) ^ 2) =
          ∑ α ∈ R, ∑ β ∈ R, c α * (starRingEnd ℂ (c β)) * phaseExp φ (α - β) n := by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul]
      have hE : phaseExp φ α n * (starRingEnd ℂ (phaseExp φ β n)) = phaseExp φ (α - β) n := by
        unfold phaseExp
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_intCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      linear_combination (c α * (starRingEnd ℂ (c β))) * hE
    push_cast
    calc
      ∑ n ∈ Icc 1 M, ((‖∑ α ∈ R, c α * phaseExp φ α n‖ : ℂ) ^ 2)
          = ∑ n ∈ Icc 1 M, ∑ α ∈ R, ∑ β ∈ R, c α * (starRingEnd ℂ (c β)) * phaseExp φ (α - β) n :=
            Finset.sum_congr rfl fun n _ => hterm n
      _ = ∑ α ∈ R, ∑ n ∈ Icc 1 M, ∑ β ∈ R, c α * (starRingEnd ℂ (c β)) * phaseExp φ (α - β) n :=
            Finset.sum_comm
      _ = ∑ α ∈ R, ∑ β ∈ R, ∑ n ∈ Icc 1 M, c α * (starRingEnd ℂ (c β)) * phaseExp φ (α - β) n :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α ∈ R, ∑ β ∈ R, c α * (starRingEnd ℂ (c β)) * ∑ n ∈ Icc 1 M, phaseExp φ (α - β) n := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [← Finset.mul_sum]
  have hfull : ∑ n ∈ Icc 1 M, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 ≤
      ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp φ (α - β) n‖ := by
    have hnorm : ∑ n ∈ Icc 1 M, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 =
        ‖((∑ n ∈ Icc 1 M, ‖∑ α ∈ R, c α * phaseExp φ α n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hnorm, hexpand]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun α _ => ?_
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun β _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖c α‖ * ‖c β‖ ≤ 1 := by nlinarith [hc_norm α, hc_norm β, norm_nonneg (c α), norm_nonneg (c β)]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by rw [one_mul])
  have hcomb := hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hfull) (Nat.cast_nonneg _))
  simpa [mul_pow] using hcomb

/-!
## Part 3: Hyperbolic major-arc clique bound (elementary telescoping proof)
-/

/-- Hyperbolic major-arc membership: `θ` lies within `Q / (q M^3)` of some `a / q` with `1 ≤ q ≤ Q`. -/
def inHypArc (M : ℕ) (Q : ℝ) (θ : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ∃ a : ℤ, (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) ≤ Q

private theorem hypArc_small_abs (M : ℕ) (Q θ : ℝ) (hQ : 1 ≤ Q) (hM : 8 * Q ^ 3 ≤ (M : ℝ) ^ 3)
    (hθ : |θ| < 1 / (2 * Q)) (harc : inHypArc M Q θ) :
    1 + (M : ℝ) ^ 3 * |θ| ≤ Q := by
  obtain ⟨q, hq1, hqQ, a, ha⟩ := harc
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ3 : (1 : ℝ) ≤ Q ^ 3 := one_le_pow₀ hQ
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 3 := by linarith
  have hQ2 : 8 * Q ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
  have ha0 : a = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have haq : 1 / Q ≤ |(a : ℝ) / q| := by
      rw [abs_div, abs_of_pos hqpos]
      calc
        1 / Q ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos hqQ
        _ ≤ |(a : ℝ)| / q := div_le_div_of_nonneg_right habs hqpos.le
    have herr : |θ - (a : ℝ) / q| ≤ Q / (M : ℝ) ^ 3 := by
      have h1 : (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| ≤ Q := by
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith [abs_nonneg (θ - (a : ℝ) / q)]
      exact (le_div_iff₀ hMpos).mpr (by linarith)
    have htri : |(a : ℝ) / q| - |θ| ≤ |θ - (a : ℝ) / q| := by
      have := abs_sub_abs_le_abs_sub ((a : ℝ) / q) θ
      rw [abs_sub_comm] at this
      exact this
    have hsmall : Q / (M : ℝ) ^ 3 ≤ 1 / (8 * Q) := by
      rw [div_le_div_iff₀ hMpos (by positivity)]
      linarith
    have hgap : 1 / Q - 1 / (2 * Q) ≤ Q / (M : ℝ) ^ 3 := by linarith
    have hdiff : 1 / Q - 1 / (2 * Q) = 1 / (2 * Q) := by field_simp; ring
    have hlt : 1 / (8 * Q) < 1 / (2 * Q) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  subst ha0
  simp only [Int.cast_zero, zero_div, sub_zero] at ha
  have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  nlinarith [abs_nonneg θ]

private theorem hypArc_same_center (M : ℕ) (Q θ1 θ2 : ℝ) (hQ : 1 ≤ Q) (hM : 8 * Q ^ 3 ≤ (M : ℝ) ^ 3)
    (hdiff : |θ1 - θ2| ≤ Q / (M : ℝ) ^ 3)
    (h1 : inHypArc M Q θ1) (h2 : inHypArc M Q θ2) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ∃ a : ℤ,
      |θ1 - (a : ℝ) / q| ≤ Q / ((q : ℝ) * (M : ℝ) ^ 3) ∧
      |θ2 - (a : ℝ) / q| ≤ Q / ((q : ℝ) * (M : ℝ) ^ 3) := by
  obtain ⟨q1, hq1, hq1Q, a1, ha1⟩ := h1
  obtain ⟨q2, hq2, hq2Q, a2, ha2⟩ := h2
  have hq1pos : (0 : ℝ) < q1 := by exact_mod_cast hq1
  have hq2pos : (0 : ℝ) < q2 := by exact_mod_cast hq2
  have hQ3 : (1 : ℝ) ≤ Q ^ 3 := one_le_pow₀ hQ
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 3 := by linarith
  have he1 : |θ1 - (a1 : ℝ) / q1| ≤ Q / ((q1 : ℝ) * (M : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have he2 : |θ2 - (a2 : ℝ) / q2| ≤ Q / ((q2 : ℝ) * (M : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsame : (a1 : ℝ) / q1 = (a2 : ℝ) / q2 := by
    by_contra hne
    have hnum_ne : (a1 : ℤ) * q2 - (a2 : ℤ) * q1 ≠ 0 := by
      intro hz
      apply hne
      rw [div_eq_div_iff hq1pos.ne' hq2pos.ne']
      have hz' : (a1 : ℝ) * q2 - (a2 : ℝ) * q1 = 0 := by exact_mod_cast hz
      linarith
    have hnum_ge : (1 : ℝ) ≤ |(a1 : ℝ) * q2 - (a2 : ℝ) * q1| := by
      have : (1 : ℤ) ≤ |a1 * (q2 : ℤ) - a2 * (q1 : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hlb : 1 / Q ^ 2 ≤ |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| := by
      have hfrac : (a1 : ℝ) / q1 - (a2 : ℝ) / q2 = ((a1 : ℝ) * q2 - (a2 : ℝ) * q1) / ((q1 : ℝ) * q2) := by
        field_simp
      rw [hfrac, abs_div, abs_of_pos (mul_pos hq1pos hq2pos)]
      calc
        1 / Q ^ 2 ≤ 1 / ((q1 : ℝ) * q2) :=
          one_div_le_one_div_of_le (mul_pos hq1pos hq2pos) (by nlinarith)
        _ ≤ |(a1 : ℝ) * q2 - (a2 : ℝ) * q1| / ((q1 : ℝ) * q2) :=
          div_le_div_of_nonneg_right hnum_ge (mul_pos hq1pos hq2pos).le
    have he1' : |θ1 - (a1 : ℝ) / q1| ≤ Q / (M : ℝ) ^ 3 := by
      refine he1.trans (div_le_div_of_nonneg_left (by positivity) hMpos ?_)
      have h1' : (1 : ℝ) ≤ q1 := by exact_mod_cast hq1
      nlinarith
    have he2' : |θ2 - (a2 : ℝ) / q2| ≤ Q / (M : ℝ) ^ 3 := by
      refine he2.trans (div_le_div_of_nonneg_left (by positivity) hMpos ?_)
      have h2' : (1 : ℝ) ≤ q2 := by exact_mod_cast hq2
      nlinarith
    have hub : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| ≤ 3 * Q / (M : ℝ) ^ 3 := by
      have htri : (a1 : ℝ) / q1 - (a2 : ℝ) / q2 =
          ((a1 : ℝ) / q1 - θ1) + (θ1 - θ2) + (θ2 - (a2 : ℝ) / q2) := by ring
      rw [htri]
      have hstep : |((a1 : ℝ) / q1 - θ1) + (θ1 - θ2) + (θ2 - (a2 : ℝ) / q2)| ≤
          |(a1 : ℝ) / q1 - θ1| + |θ1 - θ2| + |θ2 - (a2 : ℝ) / q2| :=
        (abs_add_le (((a1 : ℝ) / q1 - θ1) + (θ1 - θ2)) (θ2 - (a2 : ℝ) / q2)).trans
          (add_le_add (abs_add_le ((a1 : ℝ) / q1 - θ1) (θ1 - θ2)) le_rfl)
      rw [abs_sub_comm ((a1 : ℝ) / q1) θ1] at hstep
      have h3 : Q / (M : ℝ) ^ 3 + Q / (M : ℝ) ^ 3 + Q / (M : ℝ) ^ 3 = 3 * Q / (M : ℝ) ^ 3 := by ring
      linarith
    have hcontra : 3 * Q / (M : ℝ) ^ 3 < 1 / Q ^ 2 := by
      rw [div_lt_div_iff₀ hMpos (by positivity)]
      nlinarith
    linarith
  by_cases hle : q1 ≤ q2
  · refine ⟨q1, hq1, hq1Q, a1, he1, ?_⟩
    rw [hsame]
    refine he2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have hqle : (q1 : ℝ) ≤ q2 := by exact_mod_cast hle
    nlinarith
  · refine ⟨q2, hq2, hq2Q, a2, ?_, he2⟩
    rw [← hsame]
    refine he1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have hqle : (q2 : ℝ) ≤ q1 := by exact_mod_cast (le_of_not_ge hle)
    nlinarith

/-- Half-interval version: a `1/M^3`-separated sorted list of reals in an interval of length `< 1/2`
whose pairwise differences lie in `inHypArc M Q` has length at most `5 * Q`. -/
private theorem hypArc_sorted_bound (M : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (hM : 16 * Q ^ 3 ≤ (M : ℝ) ^ 3)
    (L : List ℝ)
    (hsep : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → (1 : ℝ) / (M : ℝ) ^ 3 ≤ L[j]'hj - L[i]'hi)
    (hdiam : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), L[j]'hj - L[i]'hi < 1 / 2)
    (harc : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), inHypArc M Q (L[j]'hj - L[i]'hi)) :
    (L.length : ℝ) ≤ 5 * Q := by
  have hQ3 : (1 : ℝ) ≤ Q ^ 3 := one_le_pow₀ hQ
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 3 := by linarith
  have hM8 : 8 * Q ^ 3 ≤ (M : ℝ) ^ 3 := by linarith
  -- Strong induction on the remaining suffix length `n = L.length - start`
  have hrec : ∀ n : ℕ, ∀ start : ℕ, start + n = L.length →
      ∀ hstart : start < L.length,
      (n : ℝ) ≤ Q + 8 * Q * (L[L.length - 1]'(by omega) - L[start]'hstart) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro start hlen hstart
      -- Find the last index `e ≥ start` in the cluster of `start` (all elements within `< 1/(2Q)` of `L[start]`)
      let P : ℕ → Prop := fun j => ∃ hj : j < L.length, start ≤ j ∧ L[j]'hj - L[start]'hstart < 1 / (2 * Q)
      have hP0 : P start := ⟨hstart, le_rfl, by rw [sub_self]; positivity⟩
      let S := (Finset.range L.length).filter fun j => P j
      have hSne : S.Nonempty := ⟨start, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hstart, hP0⟩⟩
      let e := S.max' hSne
      have he_mem : e ∈ S := Finset.max'_mem S hSne
      obtain ⟨he_lt, he_ge, he_close⟩ := (Finset.mem_filter.mp he_mem).2
      have hcluster_diam : 1 + (M : ℝ) ^ 3 * (L[e]'he_lt - L[start]'hstart) ≤ Q := by
        have hnn : 0 ≤ L[e]'he_lt - L[start]'hstart := by
          by_cases heq : start = e
          · simp [heq]
          · have := hsep start e hstart he_lt (by omega)
            linarith [show (0 : ℝ) < 1 / (M : ℝ) ^ 3 by positivity]
        have habs : |L[e]'he_lt - L[start]'hstart| = L[e]'he_lt - L[start]'hstart := abs_of_nonneg hnn
        have hlt : |L[e]'he_lt - L[start]'hstart| < 1 / (2 * Q) := habs.symm ▸ he_close
        have hsub := hypArc_small_abs M Q (L[e]'he_lt - L[start]'hstart) hQ hM8 hlt
          (harc start e hstart he_lt)
        rwa [habs] at hsub
      have hstep_lb : ∀ a b : ℕ, ∀ (ha : a < L.length) (hb : b < L.length), a ≤ b →
          ((b - a : ℕ) : ℝ) / (M : ℝ) ^ 3 ≤ L[b]'hb - L[a]'ha := by
        intro a b ha hb hab
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; simp
        | succ b ihb =>
          by_cases hba : a = b + 1
          · subst hba; simp
          · have h1 := ihb (by omega) (by omega)
            have h2 := hsep b (b + 1) (by omega) hb (by omega)
            have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
              have : b + 1 - a = (b - a) + 1 := by omega
              rw [this]; push_cast; ring
            rw [hcast, add_div]
            linarith
      let k : ℕ := e - start + 1
      have hk_le_Q : (k : ℝ) ≤ Q := by
        have hlb := hstep_lb start e hstart he_lt he_ge
        have hmul : ((e - start : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 * (L[e]'he_lt - L[start]'hstart) := by
          rw [div_le_iff₀ hMpos] at hlb
          linarith
        have hk_cast : (k : ℝ) = ((e - start : ℕ) : ℝ) + 1 := by unfold k; push_cast; ring
        linarith
      by_cases hend : e + 1 = L.length
      · have hn_eq : n = k := by unfold k; omega
        rw [hn_eq]
        have hnn : 0 ≤ L[L.length - 1]'(by omega) - L[start]'hstart := by
          by_cases h0 : start = L.length - 1
          · simp [h0]
          · have := hsep start (L.length - 1) hstart (by omega) (by omega)
            linarith [show (0 : ℝ) < 1 / (M : ℝ) ^ 3 by positivity]
        nlinarith
      · have he1_lt : e + 1 < L.length := by omega
        have he1_far : 1 / (2 * Q) ≤ L[e + 1]'he1_lt - L[start]'hstart := by
          by_contra hlt
          have hmem : e + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr he1_lt, ⟨he1_lt, by omega, lt_of_not_ge hlt⟩⟩
          have hle := Finset.le_max' S (e + 1) hmem
          omega
        -- Jump from `start` to `e + 1` is at least `k / (8 * Q)`
        have hjump : (k : ℝ) / (8 * Q) ≤ L[e + 1]'he1_lt - L[start]'hstart := by
          by_cases hk1 : k = 1
          · rw [hk1, Nat.cast_one]
            have hle : 1 / (8 * Q) ≤ 1 / (2 * Q) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            exact hle.trans he1_far
          · have hdiff_le : |(L[e + 1]'he1_lt - L[start]'hstart) - (L[e + 1]'he1_lt - L[e]'he_lt)| ≤
                Q / (M : ℝ) ^ 3 := by
              have hsub_eq : (L[e + 1]'he1_lt - L[start]'hstart) - (L[e + 1]'he1_lt - L[e]'he_lt) =
                  L[e]'he_lt - L[start]'hstart := by ring
              rw [hsub_eq, abs_of_nonneg (by
                have := hstep_lb start e hstart he_lt he_ge
                exact le_trans (by positivity) this)]
              rw [le_div_iff₀ hMpos]
              linarith
            obtain ⟨q, hq1, hqQ, a, ha1, ha2⟩ := hypArc_same_center M Q
              (L[e + 1]'he1_lt - L[start]'hstart) (L[e + 1]'he1_lt - L[e]'he_lt)
              hQ hM8 hdiff_le (harc start (e + 1) hstart he1_lt) (harc e (e + 1) he_lt he1_lt)
            have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
            have ha_ne : a ≠ 0 := by
              intro ha0
              subst ha0
              simp only [Int.cast_zero, zero_div, sub_zero] at ha1
              have hpos : 0 ≤ L[e + 1]'he1_lt - L[start]'hstart := le_trans (by positivity) he1_far
              rw [abs_of_nonneg hpos] at ha1
              have hsmall : Q / ((q : ℝ) * (M : ℝ) ^ 3) < 1 / (2 * Q) := by
                have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
                have hQ2 : 2 * Q ^ 2 < (M : ℝ) ^ 3 := by
                  have hle : Q ^ 2 ≤ Q ^ 3 := by nlinarith [sq_nonneg Q]
                  linarith
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              linarith
            have hq_bd : ((e - start : ℕ) : ℝ) * (q : ℝ) ≤ 2 * Q := by
              have hlb := hstep_lb start e hstart he_lt he_ge
              have htri : L[e]'he_lt - L[start]'hstart ≤
                  |L[e + 1]'he1_lt - L[start]'hstart - (a : ℝ) / q| +
                  |L[e + 1]'he1_lt - L[e]'he_lt - (a : ℝ) / q| := by
                have h1 := abs_sub_le (L[e + 1]'he1_lt - L[start]'hstart) ((a : ℝ) / q)
                  (L[e + 1]'he1_lt - L[e]'he_lt)
                have heq : (L[e + 1]'he1_lt - L[start]'hstart) - (L[e + 1]'he1_lt - L[e]'he_lt) =
                    L[e]'he_lt - L[start]'hstart := by ring
                rw [heq, abs_sub_comm ((a : ℝ) / q) _] at h1
                exact (le_abs_self _).trans h1
              have h2Q : Q / ((q : ℝ) * (M : ℝ) ^ 3) + Q / ((q : ℝ) * (M : ℝ) ^ 3) =
                  2 * Q / ((q : ℝ) * (M : ℝ) ^ 3) := by ring
              have h2 : ((e - start : ℕ) : ℝ) / (M : ℝ) ^ 3 ≤ 2 * Q / ((q : ℝ) * (M : ℝ) ^ 3) := by
                linarith
              have h3 : ((e - start : ℕ) : ℝ) * (q : ℝ) * (M : ℝ) ^ 3 ≤ 2 * Q * (M : ℝ) ^ 3 := by
                rw [div_le_div_iff₀ hMpos (by positivity)] at h2
                linarith
              exact le_of_mul_le_mul_right h3 hMpos
            have hk_ge2 : (k : ℝ) ≤ 2 * ((e - start : ℕ) : ℝ) := by
              have : 2 ≤ k := by omega
              have hk' : k = (e - start) + 1 := rfl
              have hnat : k ≤ 2 * (e - start) := by omega
              exact_mod_cast hnat
            have hinv_q : (k : ℝ) / (4 * Q) ≤ 1 / (q : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hqpos]
              nlinarith
            have ha_lb : 1 / (q : ℝ) ≤ |(a : ℝ) / q| := by
              rw [abs_div, abs_of_pos hqpos]
              have : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha_ne
              exact div_le_div_of_nonneg_right this hqpos.le
            have herr_small : Q / ((q : ℝ) * (M : ℝ) ^ 3) ≤ 1 / (2 * (q : ℝ)) := by
              have h2Q_le : 2 * Q ≤ (M : ℝ) ^ 3 := by
                have hQle : Q ≤ Q ^ 3 := by nlinarith [sq_nonneg (Q - 1)]
                linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hpos : 0 ≤ L[e + 1]'he1_lt - L[start]'hstart := le_trans (by positivity) he1_far
            have htri2 : |(a : ℝ) / q| - (L[e + 1]'he1_lt - L[start]'hstart) ≤
                |L[e + 1]'he1_lt - L[start]'hstart - (a : ℝ) / q| := by
              have h := abs_sub_abs_le_abs_sub ((a : ℝ) / q) (L[e + 1]'he1_lt - L[start]'hstart)
              rw [abs_of_nonneg hpos, abs_sub_comm ((a : ℝ) / q)] at h
              exact h
            have hhalf : 1 / (2 * (q : ℝ)) ≤ L[e + 1]'he1_lt - L[start]'hstart := by
              have : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp; ring
              linarith
            have hdiv2 : (k : ℝ) / (8 * Q) ≤ 1 / (2 * (q : ℝ)) := by
              have : (k : ℝ) / (8 * Q) = ((k : ℝ) / (4 * Q)) / 2 := by ring
              have : 1 / (2 * (q : ℝ)) = (1 / (q : ℝ)) / 2 := by ring
              linarith
            exact hdiv2.trans hhalf
        have hrem_n : L.length - (e + 1) < n := by omega
        have hih := ih (L.length - (e + 1)) hrem_n (e + 1) (by omega) he1_lt
        have hn_split : (n : ℝ) = (k : ℝ) + ((L.length - (e + 1) : ℕ) : ℝ) := by
          have : n = k + (L.length - (e + 1)) := by unfold k; omega
          exact_mod_cast this
        have hjump_mul : (k : ℝ) ≤ 8 * Q * (L[e + 1]'he1_lt - L[start]'hstart) := by
          rw [div_le_iff₀ (by positivity)] at hjump
          linarith
        linarith
  by_cases h0 : L.length = 0
  · rw [h0]; norm_num; linarith
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    have htop := hrec L.length 0 (by omega) hpos
    have hd : L[L.length - 1]'(by omega) - L[0]'hpos < 1 / 2 :=
      hdiam 0 (L.length - 1) hpos (by omega)
    nlinarith

/-- Hyperbolic major-arc clique bound on `[0, 1)`:
any `1/M^3`-separated finite set `R ⊆ [0, 1)` whose pairwise differences lie in `inHypArc M Q`
satisfies `R.card ≤ 10 * Q` (provided `1 ≤ Q` and `16 * Q^3 ≤ M^3`). -/
theorem hyperbolic_major_arc_clique_bound (M : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (hM : 16 * Q ^ 3 ≤ (M : ℝ) ^ 3)
    (R : Finset ℝ)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|)
    (harc : ∀ α ∈ R, ∀ β ∈ R, inHypArc M Q (α - β)) :
    (R.card : ℝ) ≤ 10 * Q := by
  classical
  let R1 := R.filter fun α => α < 1 / 2
  let R2 := R.filter fun α => 1 / 2 ≤ α
  have hsplit : R.card ≤ R1.card + R2.card := by
    have hsub : R ⊆ R1 ∪ R2 := by
      intro α hα
      by_cases h : α < 1 / 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hα, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hα, le_of_not_gt h⟩)
    exact (card_le_card hsub).trans (card_union_le R1 R2)
  have hhalf (S : Finset ℝ) (hSR : S ⊆ R) (hdiamS : ∀ α ∈ S, ∀ β ∈ S, α - β < 1 / 2) :
      (S.card : ℝ) ≤ 5 * Q := by
    let L := S.sort (· ≤ ·)
    have hlen : L.length = S.card := S.length_sort (· ≤ ·)
    rw [← hlen]
    apply hypArc_sorted_bound M Q hQ hM L
    · intro i j hi hj hij
      have hiS : L[i]'hi ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      have hjS : L[j]'hj ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
      have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
      have hle : L[i]'hi ≤ L[j]'hj := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
      have hne : L[i]'hi ≠ L[j]'hj := fun he => (Nat.ne_of_lt hij)
        (Fin.ext_iff.mp ((List.Nodup.get_inj_iff hnodup).mp (show L.get ⟨i, hi⟩ = L.get ⟨j, hj⟩ from he)))
      have hsep' := hsep (L[j]'hj) (hSR hjS) (L[i]'hi) (hSR hiS) hne.symm
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep'
    · intro i j hi hj
      exact hdiamS (L[j]'hj) ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
        (L[i]'hi) ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    · intro i j hi hj
      exact harc (L[j]'hj) (hSR ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)))
        (L[i]'hi) (hSR ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)))
  have h1 : (R1.card : ℝ) ≤ 5 * Q := by
    refine hhalf R1 (filter_subset _ _) fun α hα β hβ => ?_
    have hα1 := (mem_filter.mp hα).2
    have hβ0 := (hI β (mem_filter.mp hβ).1).1
    linarith
  have h2 : (R2.card : ℝ) ≤ 5 * Q := by
    refine hhalf R2 (filter_subset _ _) fun α hα β hβ => ?_
    have hα1 := (hI α (mem_filter.mp hα).1).2
    have hβ0 := (mem_filter.mp hβ).2
    linarith
  have hcast : (R.card : ℝ) ≤ (R1.card : ℝ) + (R2.card : ℝ) := by exact_mod_cast hsplit
  linarith

/-!
### Part 1: Distance to the nearest integer and linear exponential sums
-/

/-- Distance from a real number to the nearest integer. -/
private noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

private theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

private theorem distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| :=
  round_le x k

private theorem distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

private theorem distInt_int_add (k : ℤ) (x : ℝ) : distInt ((k : ℝ) + x) = distInt x := by
  rw [add_comm, distInt_add_int]

private theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have hle (y : ℝ) : distInt (-y) ≤ distInt y := by
    calc
      distInt (-y) ≤ |-y - ((-round y : ℤ) : ℝ)| := distInt_le_abs_sub_int (-y) (-round y)
      _ = |-(y - round y)| := by push_cast; ring_nf
      _ = distInt y := abs_neg _
  exact le_antisymm (hle x) (by simpa using hle (-x))

private theorem distInt_add_ge (x y : ℝ) : distInt x - |y| ≤ distInt (x + y) := by
  have h1 : distInt x ≤ |x - (round (x + y) : ℝ)| := distInt_le_abs_sub_int x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |x + y - (round (x + y) : ℝ)| + |y| := by
    have heq : x - (round (x + y) : ℝ) = (x + y - (round (x + y) : ℝ)) + (-y) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  unfold distInt at h1 ⊢
  linarith

private def circDist (q s : ℕ) : ℕ := min s (q - s)

private theorem distInt_div_nat (s q : ℕ) (hsq : s < q) :
    distInt ((s : ℝ) / (q : ℝ)) = ((circDist q s : ℕ) : ℝ) / (q : ℝ) := by
  unfold distInt circDist
  rw [abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hsq]

private theorem two_mul_distInt_le_abs_sin_pi (x : ℝ) :
    2 * distInt x ≤ |Real.sin (Real.pi * x)| := by
  let u : ℝ := x - round x
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round x
  have hpi : Real.pi * x = Real.pi * u + (round x : ℝ) * Real.pi := by unfold u; ring
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |u|)| := by
    rw [hpi, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg, abs_neg]
  rw [hsin_eq]
  have hs := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hu_le Real.pi_pos.le])
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * distInt x := by
    unfold distInt u
    field_simp
  rw [hsimp] at hs
  exact hs.trans (le_abs_self _)

/-- Standard cap for linear exponential sums: `L` at integers, and `min L (1 / (2 * distInt α))` elsewhere. -/
private noncomputable def linCap (L : ℝ) (α : ℝ) : ℝ :=
  if distInt α = 0 then L else min L (1 / (2 * distInt α))

private theorem linCap_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ) : 0 ≤ linCap L α := by
  unfold linCap
  split_ifs
  · exact hL
  · exact le_min hL (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (distInt_nonneg α)))

private theorem linCap_le_left (L α : ℝ) : linCap L α ≤ L := by
  unfold linCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem linCap_le_inv {L α : ℝ} (hα : 0 < distInt α) :
    linCap L α ≤ 1 / (2 * distInt α) := by
  unfold linCap
  rw [ite_eq_right hα.ne']
  exact min_le_right _ _

private theorem linCap_neg (L α : ℝ) : linCap L (-α) = linCap L α := by
  simp only [linCap, distInt_neg]

private theorem norm_exp_two_pi_I (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this]
    simp
  rw [hre, Real.exp_zero]

private theorem norm_exp_two_pi_I_sub_one (α : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) = Complex.I * ((2 * Real.pi * α : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * α / 2 = Real.pi * α by ring, Real.norm_eq_abs, abs_mul]
  norm_num

private theorem sum_Icc_pow_eq (a b : ℕ) (hab : a ≤ b) (z : ℂ) :
    ∑ n ∈ Icc a b, z ^ n = z ^ a * ∑ j ∈ range (b + 1 - a), z ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Icc] at hn
    rw [mem_range]
    omega
  · intro n1 hn1 n2 hn2 he
    rw [mem_Icc] at hn1 hn2
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨a + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rw [mem_Icc] at hn
    rw [← pow_add, Nat.add_sub_of_le hn.1]

/-- Trivial cardinality bound for a linear exponential sum on `Icc a b`. -/
private theorem norm_linear_exp_sum_le_card (a b : ℕ) (α : ℝ) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      ((Icc a b).card : ℝ) := by
  calc
    ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
        ≤ ∑ n ∈ Icc a b, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ _n ∈ Icc a b, (1 : ℝ) := by
          refine sum_congr rfl fun n _ => ?_
          have h : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [h, norm_exp_two_pi_I]
    _ = ((Icc a b).card : ℝ) := by simp

/-- Geometric-series bound for a linear exponential sum on `Icc a b` when `distInt α > 0`. -/
private theorem norm_linear_exp_sum_le_inv (a b : ℕ) (α : ℝ) (hα : 0 < distInt α) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      1 / (2 * distInt α) := by
  by_cases hab : a ≤ b
  · let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))
    have hz1 : ‖z‖ = 1 := norm_exp_two_pi_I α
    have hpow (n : ℕ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)) = z ^ n := by
      unfold z
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hsum : ∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)) =
        z ^ a * ∑ j ∈ range (b + 1 - a), z ^ j := by
      rw [sum_congr rfl fun n _ => hpow n, sum_Icc_pow_eq a b hab z]
    rw [hsum, norm_mul, norm_pow, hz1, one_pow, one_mul]
    have hchord : 4 * distInt α ≤ ‖z - 1‖ := by
      unfold z
      rw [norm_exp_two_pi_I_sub_one]
      linarith [two_mul_distInt_le_abs_sin_pi α]
    have hgeom : ‖∑ j ∈ range (b + 1 - a), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, geom_sum_mul]
      calc
        ‖z ^ (b + 1 - a) - 1‖ ≤ ‖z ^ (b + 1 - a)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
    have h4 : ‖∑ j ∈ range (b + 1 - a), z ^ j‖ * (4 * distInt α) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hchord (norm_nonneg _)).trans hgeom
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hempty : Icc a b = ∅ := Icc_eq_empty hab
    rw [hempty, sum_empty, norm_zero]
    positivity

/-- Combined linear exponential sum bound `min (b + 1 - a) (1 / (2 * distInt α))` for `a ≤ b` and `0 < distInt α`. -/
private theorem norm_linear_exp_sum_le_min (a b : ℕ) (α : ℝ) (hab : a ≤ b) (hα : 0 < distInt α) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      min ((b : ℝ) + 1 - (a : ℝ)) (1 / (2 * distInt α)) := by
  refine le_min ?_ (norm_linear_exp_sum_le_inv a b α hα)
  have hcard : ((Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
    rw [Nat.card_Icc]
    have h : a ≤ b + 1 := by omega
    rw [Nat.cast_sub h]
    push_cast
    ring
  rw [← hcard]
  exact norm_linear_exp_sum_le_card a b α

/-- Unconditional linear exponential sum bound via `linCap L α` (valid even when `α ∈ ℤ`). -/
private theorem norm_linear_exp_sum_le_linCap (a b : ℕ) (L α : ℝ)
    (hL : ((Icc a b).card : ℝ) ≤ L) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤
      linCap L α := by
  have htriv : ‖∑ n ∈ Icc a b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ ≤ L :=
    (norm_linear_exp_sum_le_card a b α).trans hL
  unfold linCap
  split_ifs with h0
  · exact htriv
  · exact le_min htriv (norm_linear_exp_sum_le_inv a b α (lt_of_le_of_ne (distInt_nonneg α) (Ne.symm h0)))

/-!
### Part 2: Complete-interval Weyl differencing for cubics
-/

private theorem E_mul_conj (φ : ℕ → ℤ) (θ : ℝ) (x y : ℕ) :
    phaseExp φ θ x * (starRingEnd ℂ) (phaseExp φ θ y) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((φ x - φ y : ℤ) : ℂ) * (θ : ℂ)) := by
  unfold phaseExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Positive-shift single-step Weyl differencing on `Icc 1 L` for an arbitrary integer phase `φ`. -/
private theorem weyl_diff_one_step (φ : ℕ → ℤ) (L : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Icc 1 L, phaseExp φ θ n‖ ^ 2 ≤
      (L : ℝ) + 2 * ∑ h ∈ Icc 1 (L - 1),
        ‖∑ n ∈ Icc 1 (L - h), phaseExp (fun n => φ (n + h) - φ n) θ n‖ := by
  let S : ℂ := ∑ n ∈ Icc 1 L, phaseExp φ θ n
  let P : Finset (ℕ × ℕ) := Icc 1 L ×ˢ Icc 1 L
  let D : Finset (ℕ × ℕ) := P.filter fun p => p.1 = p.2
  let U : Finset (ℕ × ℕ) := P.filter fun p => p.2 < p.1
  let V : Finset (ℕ × ℕ) := P.filter fun p => p.1 < p.2
  let F : ℕ × ℕ → ℂ := fun p => phaseExp φ θ p.1 * (starRingEnd ℂ) (phaseExp φ θ p.2)
  have hS2 : ((‖S‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ P, F p := by
    rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) = (‖S‖ : ℂ) ^ 2 by push_cast; ring, ← Complex.mul_conj']
    unfold S P F
    rw [map_sum, sum_mul_sum, ← sum_product']
  have hPeq : P = D ∪ U ∪ V := by
    ext p
    simp only [D, U, V, mem_union, mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inr ⟨hp, hlt⟩
      · exact Or.inl (Or.inl ⟨hp, heq⟩)
      · exact Or.inl (Or.inr ⟨hp, hgt⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisjDU : Disjoint D U := by
    rw [disjoint_left]
    intro p h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  have hdisjDUV : Disjoint (D ∪ U) V := by
    rw [disjoint_left]
    intro p h1 h2
    have e2 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with hD | hU
    · have e1 := (mem_filter.mp hD).2; omega
    · have e1 := (mem_filter.mp hU).2; omega
  have hsplit : ∑ p ∈ P, F p = (∑ p ∈ D, F p) + (∑ p ∈ U, F p) + (∑ p ∈ V, F p) := by
    rw [hPeq, sum_union hdisjDUV, sum_union hdisjDU]
  have hDsum : ∑ p ∈ D, F p = (L : ℂ) := by
    have hbij : ∑ p ∈ D, F p = ∑ n ∈ Icc 1 L, (1 : ℂ) := by
      refine sum_nbij' (fun p => p.1) (fun n => (n, n)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro n hn
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hn, hn⟩, rfl⟩
      · intro p hp
        have heq := (mem_filter.mp hp).2
        exact Prod.ext rfl heq
      · intro _ _; rfl
      · intro p hp
        have heq := (mem_filter.mp hp).2
        unfold F
        rw [E_mul_conj, heq, sub_self]
        simp
    rw [hbij, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have : L + 1 - 1 = L := by omega
    rw [this]
  have hVsum : ∑ p ∈ V, F p = (starRingEnd ℂ) (∑ p ∈ U, F p) := by
    rw [map_sum]
    refine sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hP
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p hp
      obtain ⟨hP, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hP
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _
      unfold F
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [mul_comm]
  have hUsum : ∑ p ∈ U, F p =
      ∑ h ∈ Icc 1 (L - 1), ∑ n ∈ Icc 1 (L - h), phaseExp (fun n => φ (n + h) - φ n) θ n := by
    have hsigma : ∑ h ∈ Icc 1 (L - 1), ∑ n ∈ Icc 1 (L - h), phaseExp (fun n => φ (n + h) - φ n) θ n =
        ∑ x ∈ (Icc 1 (L - 1)).sigma (fun h => Icc 1 (L - h)),
          phaseExp (fun n => φ (n + x.1) - φ n) θ x.2 :=
      Finset.sum_sigma' (Icc 1 (L - 1)) (fun h => Icc 1 (L - h))
        (fun h n => phaseExp (fun m => φ (m + h) - φ m) θ n)
    rw [hsigma]
    refine sum_nbij' (fun p => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun x => (x.2 + x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hP
      rw [mem_Icc] at h1 h2
      rw [mem_sigma]
      dsimp only
      exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sigma.mp hx
      rw [mem_Icc] at hx1 hx2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
    · intro p hp
      have hlt := (mem_filter.mp hp).2
      dsimp only
      exact Prod.ext (by omega) rfl
    · intro x _
      rcases x with ⟨h, n⟩
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro p hp
      have hlt := (mem_filter.mp hp).2
      unfold F
      rw [E_mul_conj]
      unfold phaseExp
      have he : p.2 + (p.1 - p.2) = p.1 := by omega
      simp only [he]
  have hnorm_eq : ‖S‖ ^ 2 = ‖((‖S‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hnorm_eq, hS2, hsplit, hDsum, hVsum]
  calc
    ‖(L : ℂ) + (∑ p ∈ U, F p) + (starRingEnd ℂ) (∑ p ∈ U, F p)‖
        ≤ ‖(L : ℂ) + ∑ p ∈ U, F p‖ + ‖(starRingEnd ℂ) (∑ p ∈ U, F p)‖ := norm_add_le _ _
    _ ≤ (‖(L : ℂ)‖ + ‖∑ p ∈ U, F p‖) + ‖∑ p ∈ U, F p‖ := by
          rw [Complex.norm_conj]
          exact add_le_add (norm_add_le _ _) le_rfl
    _ = (L : ℝ) + 2 * ‖∑ p ∈ U, F p‖ := by
          rw [Complex.norm_natCast]
          ring
    _ ≤ (L : ℝ) + 2 * ∑ h ∈ Icc 1 (L - 1),
          ‖∑ n ∈ Icc 1 (L - h), phaseExp (fun n => φ (n + h) - φ n) θ n‖ := by
          rw [hUsum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))

private theorem cubic_eval_ws (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

private theorem cubic_second_diff_ws (P : Polynomial ℤ) (hP : P.natDegree = 3) (n h k : ℕ) :
    (evalPhase P (n + k + h) - evalPhase P (n + k)) -
      (evalPhase P (n + h) - evalPhase P n) =
      6 * P.coeff 3 * (h : ℤ) * (k : ℤ) * (n : ℤ) +
        (3 * P.coeff 3 * (h : ℤ) * (k : ℤ) * ((h : ℤ) + (k : ℤ)) +
          2 * P.coeff 2 * (h : ℤ) * (k : ℤ)) := by
  unfold evalPhase
  simp only [cubic_eval_ws P hP]
  push_cast
  ring

/-- Complete-interval cubic Weyl twice-differencing inequality. -/
theorem cubic_weyl_twice_diff (P : Polynomial ℤ) (hP : P.natDegree = 3) (M : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤
      10 * (M : ℝ) ^ 3 +
        16 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
          linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
  let S : ℂ := ∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n
  let S1 : ℕ → ℂ := fun h =>
    ∑ n ∈ Icc 1 (M - h), phaseExp (fun n => evalPhase P (n + h) - evalPhase P n) θ n
  have hstep1 : ‖S‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ :=
    weyl_diff_one_step (evalPhase P) M θ
  have hS4_step : ‖S‖ ^ 4 ≤ 2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖S‖) hstep1 2
    have h2 : ((M : ℝ) + 2 * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖) ^ 2 ≤
        2 * (M : ℝ) ^ 2 + 8 * (∑ h ∈ Icc 1 (M - 1), ‖S1 h‖) ^ 2 := by
      nlinarith [sq_nonneg ((M : ℝ) - 2 * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖)]
    have hcs : (∑ h ∈ Icc 1 (M - 1), ‖S1 h‖) ^ 2 ≤
        ((Icc 1 (M - 1)).card : ℝ) * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : ((Icc 1 (M - 1)).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show M - 1 + 1 - 1 ≤ M by omega)
    have hcsM : (∑ h ∈ Icc 1 (M - 1), ‖S1 h‖) ^ 2 ≤
        (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
    have hpow4 : (‖S‖ ^ 2) ^ 2 = ‖S‖ ^ 4 := by ring
    rw [hpow4] at hsq
    linarith
  have hS1_bd (h : ℕ) (hh : h ∈ Icc 1 (M - 1)) :
      ‖S1 h‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
    have h2 := weyl_diff_one_step (fun n => evalPhase P (n + h) - evalPhase P n) (M - h) θ
    have hMh_le : ((M - h : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M h
    have hinner (k : ℕ) :
        ‖∑ n ∈ Icc 1 (M - h - k),
          phaseExp (fun n => (evalPhase P (n + k + h) - evalPhase P (n + k)) -
            (evalPhase P (n + h) - evalPhase P n)) θ n‖ ≤
          linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
      let c0 : ℤ := 3 * P.coeff 3 * (h : ℤ) * (k : ℤ) * ((h : ℤ) + (k : ℤ)) +
        2 * P.coeff 2 * (h : ℤ) * (k : ℤ)
      let fac : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c0 : ℝ) * θ : ℝ))
      have hfac_norm : ‖fac‖ = 1 := norm_exp_two_pi_I ((c0 : ℝ) * θ)
      have hrew : ∑ n ∈ Icc 1 (M - h - k),
            phaseExp (fun n => (evalPhase P (n + k + h) - evalPhase P (n + k)) -
              (evalPhase P (n + h) - evalPhase P n)) θ n =
          fac * ∑ n ∈ Icc 1 (M - h - k),
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ : ℝ) : ℂ) * (n : ℂ)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        unfold phaseExp fac
        dsimp only
        rw [cubic_second_diff_ws P hP n h k, ← Complex.exp_add]
        congr 1
        unfold c0
        push_cast
        ring
      rw [hrew, norm_mul, hfac_norm, one_mul]
      apply norm_linear_exp_sum_le_linCap
      rw [Nat.card_Icc]
      exact_mod_cast (show M - h - k + 1 - 1 ≤ M by omega)
    have hsub : Icc 1 (M - h - 1) ⊆ Icc 1 (M - 1) := by
      intro k hk
      rw [mem_Icc] at hk ⊢
      omega
    have hsum_le : ∑ k ∈ Icc 1 (M - h - 1),
          ‖∑ n ∈ Icc 1 (M - h - k),
            phaseExp (fun n => (evalPhase P (n + k + h) - evalPhase P (n + k)) -
              (evalPhase P (n + h) - evalPhase P n)) θ n‖ ≤
        ∑ k ∈ Icc 1 (M - 1),
          linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
      calc
        _ ≤ ∑ k ∈ Icc 1 (M - h - 1),
              linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) :=
            sum_le_sum fun k _ => hinner k
        _ ≤ ∑ k ∈ Icc 1 (M - 1),
              linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => linCap_nonneg (Nat.cast_nonneg M) _
    exact h2.trans (add_le_add hMh_le (mul_le_mul_of_nonneg_left hsum_le (by norm_num)))
  have hsum_S1 : ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ ^ 2 ≤
      (M : ℝ) ^ 2 + 2 * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
    calc
      ∑ h ∈ Icc 1 (M - 1), ‖S1 h‖ ^ 2
          ≤ ∑ h ∈ Icc 1 (M - 1),
              ((M : ℝ) + 2 * ∑ k ∈ Icc 1 (M - 1),
                linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ)) :=
            sum_le_sum hS1_bd
      _ = ((Icc 1 (M - 1)).card : ℝ) * (M : ℝ) +
            2 * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      _ ≤ (M : ℝ) ^ 2 + 2 * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
            have hcard : ((Icc 1 (M - 1)).card : ℝ) ≤ (M : ℝ) := by
              rw [Nat.card_Icc]
              exact_mod_cast (show M - 1 + 1 - 1 ≤ M by omega)
            nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hcomb : ‖S‖ ^ 4 ≤ 2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) ^ 3 +
      16 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_S1 (by positivity : (0 : ℝ) ≤ 8 * (M : ℝ))
    linarith
  have hM23 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpos
      nlinarith [sq_nonneg (M : ℝ)]
  linarith

/-- Grouping a double sum over `h, k ∈ Icc 1 (M - 1)` by the product `d = h * k ∈ Icc 1 (M^2)`. -/
private theorem sum_hk_le_sum_divisors (M : ℕ) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) :
    ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1), g (h * k) ≤
      ∑ d ∈ Icc 1 (M ^ 2), (d.divisors.card : ℝ) * g d := by
  let S : Finset (ℕ × ℕ) := Icc 1 (M - 1) ×ˢ Icc 1 (M - 1)
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 (M ^ 2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_Icc] at h1 h2 ⊢
    refine ⟨Nat.mul_pos h1.1 h2.1, ?_⟩
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [← sum_product']
  rw [← sum_fiberwise_of_maps_to' (s := S) (t := Icc 1 (M ^ 2)) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (f := g) hmaps]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg d)
  have hd_pos : 0 < d := (mem_Icc.mp hd).1
  have hcard : (S.filter fun p => p.1 * p.2 = d).card ≤ d.divisors.card := by
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) ?_ ?_
    · intro p hp
      obtain ⟨_, hmul⟩ := mem_filter.mp hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hd_pos.ne'⟩
    · intro p hp q hq heq
      obtain ⟨hpS, hpmul⟩ := mem_filter.mp hp
      obtain ⟨_, hqmul⟩ := mem_filter.mp hq
      have hp1 : 0 < p.1 := (mem_Icc.mp (mem_product.mp hpS).1).1
      dsimp only at heq
      have h2 : p.2 = q.2 := Nat.mul_left_cancel hp1 (hpmul.trans (hqmul.symm.trans (by rw [heq])))
      exact Prod.ext heq h2
  exact_mod_cast hcard

/-!
### Part 3: Rational approximation reciprocal sum bound
-/

/-- Elementary harmonic sum bound `∑_{t=1}^q 1/t ≤ 2 * log (2 * q)` for `1 ≤ q`. -/
private theorem harmonic_sum_le_log (q : ℕ) (hq : 1 ≤ q) :
    ∑ t ∈ Icc 1 q, (1 : ℝ) / (t : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) := by
  have hstep : ∀ n : ℕ, 1 ≤ n → ∑ t ∈ Icc 1 n, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 1 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at h
        have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
        linarith
      push_cast
      linarith
  have h1 : 1 ≤ 2 * Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp] at hlog
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have h2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
    Real.log_mul (by norm_num) hqpos.ne'
  linarith [hstep q hq]

/-- Single-block rational approximation bound for `q` consecutive multiples of `θ`. -/
private theorem linCap_block_sum_le (M θ : ℝ) (hM : 0 ≤ M) (q : ℕ) (hq : 1 ≤ q)
    (a : ℤ) (haq : Nat.Coprime a.natAbs q)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (j : ℕ) :
    ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ) ≤
      5 * M + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqzpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let β : ℝ := θ - (a : ℝ) / (q : ℝ)
  let γ : ℝ := ((j * q : ℕ) : ℝ) * β
  let c : ℤ := round ((q : ℝ) * γ)
  let δ : ℝ := (q : ℝ) * γ - (c : ℝ)
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * γ)
  let f : ℕ → ℕ := fun r => (((r : ℤ) * a + c) % (q : ℤ)).toNat
  let g : ℕ → ℝ := fun s =>
    if circDist q s ≤ 2 then M else (q : ℝ) / ((circDist q s : ℕ) : ℝ)
  have hg_nonneg (s : ℕ) : 0 ≤ g s := by
    unfold g
    split_ifs
    · exact hM
    · positivity
  have hf_lt (r : ℕ) : f r < q := by
    unfold f
    have hnn : 0 ≤ ((r : ℤ) * a + c) % (q : ℤ) := Int.emod_nonneg _ hqzpos.ne'
    have hlt : ((r : ℤ) * a + c) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqzpos
    omega
  have hf_cast (r : ℕ) : (f r : ℤ) = ((r : ℤ) * a + c) % (q : ℤ) := by
    unfold f
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqzpos.ne')
  have hterm (r : ℕ) (hr : r ∈ Icc 1 q) :
      linCap M (((j * q + r : ℕ) : ℝ) * θ) ≤ g (f r) := by
    rw [mem_Icc] at hr
    unfold g
    split_ifs with hsmall
    · exact linCap_le_left M _
    · have hd3 : 3 ≤ circDist q (f r) := by omega
      let k : ℤ := ((r : ℤ) * a + c) / (q : ℤ)
      have hdivmod : (q : ℤ) * k + (f r : ℤ) = (r : ℤ) * a + c := by
        rw [hf_cast]
        exact Int.mul_ediv_add_emod ((r : ℤ) * a + c) (q : ℤ)
      have hdivmodR : (q : ℝ) * (k : ℝ) + (f r : ℝ) = (r : ℝ) * (a : ℝ) + (c : ℝ) := by
        exact_mod_cast hdivmod
      let η : ℝ := δ / (q : ℝ) + (r : ℝ) * β
      have hdecomp : ((j * q + r : ℕ) : ℝ) * θ =
          (((j : ℤ) * a + k : ℤ) : ℝ) + ((f r : ℝ) / (q : ℝ) + η) := by
        have hθ : θ = (a : ℝ) / (q : ℝ) + β := by unfold β; ring
        have hγ : γ = ((c : ℝ) + δ) / (q : ℝ) := by
          unfold δ
          field_simp
          ring
        rw [hθ]
        have h1 : ((j * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
            (j : ℝ) * (a : ℝ) + ((r : ℝ) * (a : ℝ) + (c : ℝ)) / (q : ℝ) + η := by
          unfold η
          have hγ' : ((j : ℝ) * (q : ℝ)) * β = ((c : ℝ) + δ) / (q : ℝ) := by
            have : ((j * q : ℕ) : ℝ) = (j : ℝ) * (q : ℝ) := by push_cast; ring
            rw [← this]
            exact hγ
          push_cast
          field_simp at hγ' ⊢
          nlinarith
        rw [h1, ← hdivmodR]
        push_cast
        field_simp
        ring
      have hη : |η| ≤ 3 / (2 * (q : ℝ)) := by
        have hrle : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.2
        have hβ : |β| ≤ 1 / (q : ℝ) ^ 2 := happrox
        have h1 : |δ / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_div, abs_of_pos hqpos, div_le_div_iff₀ hqpos (by positivity)]
          nlinarith
        have h2 : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          calc
            (r : ℝ) * |β| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
              mul_le_mul hrle hβ (abs_nonneg _) hqpos.le
            _ = 1 / (q : ℝ) := by field_simp
        have htri : |η| ≤ |δ / (q : ℝ)| + |(r : ℝ) * β| := abs_add_le _ _
        have h3 : 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) = 3 / (2 * (q : ℝ)) := by field_simp; ring
        linarith
      have hdist_ge : ((circDist q (f r) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
          distInt (((j * q + r : ℕ) : ℝ) * θ) := by
        rw [hdecomp, distInt_int_add]
        have hge := distInt_add_ge ((f r : ℝ) / (q : ℝ)) η
        rw [distInt_div_nat (f r) q (hf_lt r)] at hge
        have hd3R : (3 : ℝ) ≤ ((circDist q (f r) : ℕ) : ℝ) := by exact_mod_cast hd3
        have hcalc : ((circDist q (f r) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
            ((circDist q (f r) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          have heq : ((circDist q (f r) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) -
              ((circDist q (f r) : ℕ) : ℝ) / (2 * (q : ℝ)) =
              (((circDist q (f r) : ℕ) : ℝ) - 3) / (2 * (q : ℝ)) := by field_simp; ring
          have hnn : 0 ≤ (((circDist q (f r) : ℕ) : ℝ) - 3) / (2 * (q : ℝ)) :=
            div_nonneg (by linarith) (by positivity)
          linarith
        linarith
      have hdpos : (0 : ℝ) < ((circDist q (f r) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < circDist q (f r) by omega)
      have hdist_pos : 0 < distInt (((j * q + r : ℕ) : ℝ) * θ) :=
        lt_of_lt_of_le (div_pos hdpos (by positivity)) hdist_ge
      calc
        linCap M (((j * q + r : ℕ) : ℝ) * θ)
            ≤ 1 / (2 * distInt (((j * q + r : ℕ) : ℝ) * θ)) := linCap_le_inv hdist_pos
        _ ≤ 1 / (2 * (((circDist q (f r) : ℕ) : ℝ) / (2 * (q : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdist_ge (by norm_num))
        _ = (q : ℝ) / ((circDist q (f r) : ℕ) : ℝ) := by field_simp
  have hf_inj : Set.InjOn f ↑(Icc 1 q) := by
    intro r1 hr1 r2 hr2 heq
    simp only [mem_coe, mem_Icc] at hr1 hr2
    have hmod : ((r1 : ℤ) * a + c) % (q : ℤ) = ((r2 : ℤ) * a + c) % (q : ℤ) := by
      rw [← hf_cast r1, ← hf_cast r2, heq]
    have hdvdZ : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * a := by
      have hsub : ((r1 : ℤ) * a + c) - ((r2 : ℤ) * a + c) = ((r1 : ℤ) - (r2 : ℤ)) * a := by ring
      rw [← hsub]
      exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have hdvdN : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs * a.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hdvdZ
    have hdvd_diff : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs :=
      haq.symm.dvd_of_dvd_mul_right hdvdN
    have hlt_diff : ((r1 : ℤ) - (r2 : ℤ)).natAbs < q := by omega
    have hzero : ((r1 : ℤ) - (r2 : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
    omega
  have hsum_le_range : ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ) ≤
      ∑ s ∈ range q, g s := by
    calc
      ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ)
          ≤ ∑ r ∈ Icc 1 q, g (f r) := sum_le_sum hterm
      _ = ∑ s ∈ (Icc 1 q).image f, g s := (sum_image hf_inj).symm
      _ ≤ ∑ s ∈ range q, g s := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => hg_nonneg s
            intro s hs
            obtain ⟨r, _, rfl⟩ := mem_image.mp hs
            exact mem_range.mpr (hf_lt r)
  let Ssmall := (range q).filter fun s => circDist q s ≤ 2
  let Sbig := (range q).filter fun s => ¬ circDist q s ≤ 2
  have hsplit_range : ∑ s ∈ range q, g s = (∑ s ∈ Ssmall, g s) + (∑ s ∈ Sbig, g s) :=
    (sum_filter_add_sum_filter_not (range q) (fun s => circDist q s ≤ 2) g).symm
  have hSsmall : ∑ s ∈ Ssmall, g s ≤ 5 * M := by
    have hcard : Ssmall.card ≤ 5 := by
      have hsub : Ssmall ⊆ ({0, 1, 2, q - 2, q - 1} : Finset ℕ) := by
        intro s hs
        obtain ⟨hr, hmin⟩ := mem_filter.mp hs
        rw [mem_range] at hr
        unfold circDist at hmin
        simp only [mem_insert, mem_singleton]
        omega
      calc
        Ssmall.card ≤ ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card := card_le_card hsub
        _ ≤ 5 := by
          refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
    have hval : ∑ s ∈ Ssmall, g s = (Ssmall.card : ℝ) * M := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun s hs => ?_
      unfold g
      rw [ite_eq_left (mem_filter.mp hs).2]
    rw [hval]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
  have hSbig : ∑ s ∈ Sbig, g s ≤ 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
    let Slo := Sbig.filter fun s => 2 * s ≤ q
    let Shi := Sbig.filter fun s => ¬ 2 * s ≤ q
    have hsplit_big : ∑ s ∈ Sbig, g s = (∑ s ∈ Slo, g s) + (∑ s ∈ Shi, g s) :=
      (sum_filter_add_sum_filter_not Sbig (fun s => 2 * s ≤ q) g).symm
    have hlo : ∑ s ∈ Slo, g s ≤ ∑ t ∈ Icc 1 q, (q : ℝ) / (t : ℝ) := by
      have heq : ∑ s ∈ Slo, g s = ∑ s ∈ Slo, (q : ℝ) / (s : ℝ) := by
        refine sum_congr rfl fun s hs => ?_
        obtain ⟨hsB, h2s⟩ := mem_filter.mp hs
        have hnot := (mem_filter.mp hsB).2
        have hcd : circDist q s = s := by unfold circDist; omega
        unfold g
        rw [ite_eq_right hnot, hcd]
      rw [heq]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro s hs
      obtain ⟨hsB, h2s⟩ := mem_filter.mp hs
      obtain ⟨hsR, hnot⟩ := mem_filter.mp hsB
      rw [mem_range] at hsR
      unfold circDist at hnot
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hhi : ∑ s ∈ Shi, g s ≤ ∑ t ∈ Icc 1 q, (q : ℝ) / (t : ℝ) := by
      have heq : ∑ s ∈ Shi, g s = ∑ s ∈ Shi, (q : ℝ) / ((q - s : ℕ) : ℝ) := by
        refine sum_congr rfl fun s hs => ?_
        obtain ⟨hsB, h2s⟩ := mem_filter.mp hs
        have hnot := (mem_filter.mp hsB).2
        have hcd : circDist q s = q - s := by unfold circDist; omega
        unfold g
        rw [ite_eq_right hnot, hcd]
      rw [heq]
      have hinj : Set.InjOn (fun s : ℕ => q - s) ↑Shi := by
        intro s1 hs1 s2 hs2 h
        dsimp only at h
        have h1 := mem_range.mp (mem_filter.mp (mem_filter.mp hs1).1).1
        have h2 := mem_range.mp (mem_filter.mp (mem_filter.mp hs2).1).1
        omega
      rw [← sum_image (f := fun t : ℕ => (q : ℝ) / (t : ℝ)) (g := fun s : ℕ => q - s) hinj]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have hsR := mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hharm : ∑ t ∈ Icc 1 q, (q : ℝ) / (t : ℝ) ≤ 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
      have hpull : ∑ t ∈ Icc 1 q, (q : ℝ) / (t : ℝ) = (q : ℝ) * ∑ t ∈ Icc 1 q, (1 : ℝ) / (t : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        ring
      rw [hpull]
      linarith [mul_le_mul_of_nonneg_left (harmonic_sum_le_log q hq) hqpos.le]
    linarith
  linarith

/-- Classic rational approximation reciprocal sum bound (Vaughan Lemma 2.2). -/
theorem linCap_rational_sum_bound (M θ : ℝ) (hM : 0 ≤ M) (H q : ℕ) (hq : 1 ≤ q)
    (a : ℤ) (haq : Nat.Coprime a.natAbs q)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Icc 1 H, linCap M ((m : ℝ) * θ) ≤
      ((H : ℝ) / (q : ℝ) + 1) * (5 * M + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
  let B : Finset (ℕ × ℕ) := range (H / q + 1) ×ˢ Icc 1 q
  let F : ℕ × ℕ → ℕ := fun p => p.1 * q + p.2
  have hsub : Icc 1 H ⊆ B.image F := by
    intro m hm
    rw [mem_Icc] at hm
    refine mem_image.mpr ⟨((m - 1) / q, (m - 1) % q + 1), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_range.mpr ?_, mem_Icc.mpr ⟨by omega, ?_⟩⟩
      · have hdiv : (m - 1) / q ≤ H / q := Nat.div_le_div_right (by omega)
        omega
      · have hmod : (m - 1) % q < q := Nat.mod_lt (m - 1) hq
        omega
    · dsimp only [F]
      have hdm := Nat.div_add_mod (m - 1) q
      rw [mul_comm] at hdm
      omega
  have hcover : ∑ m ∈ Icc 1 H, linCap M ((m : ℝ) * θ) ≤
      ∑ j ∈ range (H / q + 1), ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ) := by
    have hinj : Set.InjOn F ↑B := by
      intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hr1⟩ := mem_product.mp hp1
      obtain ⟨_, hr2⟩ := mem_product.mp hp2
      rw [mem_Icc] at hr1 hr2
      dsimp only [F] at heq
      have h1 : (p1.1 * q + (p1.2 - 1)) = (p2.1 * q + (p2.2 - 1)) := by omega
      have hq1 : p1.1 = (p1.1 * q + (p1.2 - 1)) / q := by
        rw [Nat.add_div_of_dvd_right (dvd_mul_left q p1.1),
          Nat.mul_div_cancel _ hq, Nat.div_eq_of_lt (by omega), add_zero]
      have hq2 : p2.1 = (p2.1 * q + (p2.2 - 1)) / q := by
        rw [Nat.add_div_of_dvd_right (dvd_mul_left q p2.1),
          Nat.mul_div_cancel _ hq, Nat.div_eq_of_lt (by omega), add_zero]
      have hp12 : p1.1 = p2.1 := by rw [hq1, h1, ← hq2]
      rw [hp12] at heq
      exact Prod.ext hp12 (by omega)
    calc
      ∑ m ∈ Icc 1 H, linCap M ((m : ℝ) * θ)
          ≤ ∑ m ∈ B.image F, linCap M ((m : ℝ) * θ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => linCap_nonneg hM _
      _ = ∑ p ∈ B, linCap M ((F p : ℝ) * θ) := sum_image hinj
      _ = ∑ j ∈ range (H / q + 1), ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ) :=
            sum_product _ _ _
  have hblocks : ∑ j ∈ range (H / q + 1), ∑ r ∈ Icc 1 q, linCap M (((j * q + r : ℕ) : ℝ) * θ) ≤
      ((H / q + 1 : ℕ) : ℝ) * (5 * M + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
    calc
      _ ≤ ∑ _j ∈ range (H / q + 1), (5 * M + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) :=
            sum_le_sum fun j _ => linCap_block_sum_le M θ hM q hq a haq happrox j
      _ = ((H / q + 1 : ℕ) : ℝ) * (5 * M + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
            rw [sum_const, card_range, nsmul_eq_mul]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv_le : ((H / q + 1 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) + 1 := by
    push_cast
    have h : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self H q
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  exact (hcover.trans hblocks).trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))

/-!
### Part 4: Complete-interval cubic Weyl bound and minor-arc corollaries
-/

private theorem log_two_mul_cube_le (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : 2 ≤ M) :
    Real.log (2 * (M : ℝ) ^ 3) ≤ ((6 / ε) * (2 : ℝ) ^ (ε / 6)) * (M : ℝ) ^ (ε / 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hδ : 0 < ε / 6 := by positivity
  have hx : 0 < 2 * (M : ℝ) ^ 3 := by positivity
  have hrpow_pos : 0 < (2 * (M : ℝ) ^ 3) ^ (ε / 6) := Real.rpow_pos_of_pos hx _
  have hlog := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow hx] at hlog
  have hsplit : (2 * (M : ℝ) ^ 3) ^ (ε / 6) = (2 : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hMpos.le]
    congr 2
    norm_num
    ring
  rw [hsplit] at hlog
  have hdiv : Real.log (2 * (M : ℝ) ^ 3) ≤ ((2 : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 2)) / (ε / 6) := by
    rw [le_div_iff₀ hδ]
    linarith
  calc
    Real.log (2 * (M : ℝ) ^ 3) ≤ ((2 : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 2)) / (ε / 6) := hdiv
    _ = ((6 / ε) * (2 : ℝ) ^ (ε / 6)) * (M : ℝ) ^ (ε / 2) := by field_simp

private theorem cubic_weyl_double_sum_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (M : ℕ) (hM : 2 ≤ M) (θ Ctau ε : ℝ) (hCtau : 0 < Ctau)
    (Htau : ∀ D : ℤ, D.natAbs ≤ 1 * M ^ 3 → (2 * (D.natAbs.divisors.card : ℝ)) ^ 2 ≤ Ctau * (M : ℝ) ^ (ε / 2)) :
    let K : ℕ := 6 * (P.coeff 3).natAbs
    ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) ≤
      Ctau * (M : ℝ) ^ (ε / 2) * ∑ m ∈ Icc 1 (K * M ^ 2), linCap (M : ℝ) ((m : ℝ) * θ) := by
  dsimp only
  let A0 : ℕ := (P.coeff 3).natAbs
  have hA0 : 1 ≤ A0 := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (cubic_leading_ne_zero P hP))
  let K : ℕ := 6 * A0
  have hsign (h k : ℕ) :
      linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) =
        linCap (M : ℝ) (((K * (h * k) : ℕ) : ℝ) * θ) := by
    have habs : (P.coeff 3 : ℝ) = (A0 : ℝ) ∨ (P.coeff 3 : ℝ) = -(A0 : ℝ) := by
      unfold A0
      rcases Int.natAbs_eq (P.coeff 3) with hpos | hneg
      · left
        have hR : ((P.coeff 3 : ℤ) : ℝ) = (((P.coeff 3).natAbs : ℤ) : ℝ) := by exact_mod_cast hpos
        simpa using hR
      · right
        have hZ : (P.coeff 3 : ℤ) = -((P.coeff 3).natAbs : ℤ) := by omega
        have hR : ((P.coeff 3 : ℤ) : ℝ) = (-((P.coeff 3).natAbs : ℤ) : ℝ) := by exact_mod_cast hZ
        simpa using hR
    rcases habs with hpos | hneg
    · congr 1
      unfold K
      rw [hpos]; push_cast; ring
    · rw [← linCap_neg]
      congr 1
      unfold K
      rw [hneg]; push_cast; ring
  have hrew : ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) =
      ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
        linCap (M : ℝ) (((K * (h * k) : ℕ) : ℝ) * θ) :=
    sum_congr rfl fun h _ => sum_congr rfl fun k _ => hsign h k
  rw [hrew]
  have hdiv := sum_hk_le_sum_divisors M (fun d => linCap (M : ℝ) (((K * d : ℕ) : ℝ) * θ))
    (fun d => linCap_nonneg (Nat.cast_nonneg M) _)
  have htau_bd : ∑ d ∈ Icc 1 (M ^ 2),
        (d.divisors.card : ℝ) * linCap (M : ℝ) (((K * d : ℕ) : ℝ) * θ) ≤
      Ctau * (M : ℝ) ^ (ε / 2) *
        ∑ d ∈ Icc 1 (M ^ 2), linCap (M : ℝ) (((K * d : ℕ) : ℝ) * θ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    refine mul_le_mul_of_nonneg_right ?_ (linCap_nonneg (Nat.cast_nonneg M) _)
    have hdle : (d : ℤ).natAbs ≤ 1 * M ^ 3 := by
      have h2 := (mem_Icc.mp hd).2
      have h23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      simp only [Int.natAbs_natCast, one_mul]
      exact h2.trans h23
    have hu := Htau (d : ℤ) hdle
    simp only [Int.natAbs_natCast] at hu
    have hle : (d.divisors.card : ℝ) ≤ (2 * (d.divisors.card : ℝ)) ^ 2 := by
      exact_mod_cast (show d.divisors.card ≤ (2 * d.divisors.card) ^ 2 by nlinarith)
    exact hle.trans hu
  have hinj_sum : ∑ d ∈ Icc 1 (M ^ 2), linCap (M : ℝ) (((K * d : ℕ) : ℝ) * θ) ≤
      ∑ m ∈ Icc 1 (K * M ^ 2), linCap (M : ℝ) ((m : ℝ) * θ) := by
    have hKpos : 0 < K := by unfold K; omega
    have hinj : Set.InjOn (fun d : ℕ => K * d) ↑(Icc 1 (M ^ 2)) :=
      fun _ _ _ _ he => Nat.mul_left_cancel hKpos he
    rw [← sum_image (f := fun m : ℕ => linCap (M : ℝ) ((m : ℝ) * θ)) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => linCap_nonneg (Nat.cast_nonneg M) _
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    rw [mem_Icc] at hd ⊢
    exact ⟨Nat.mul_pos hKpos hd.1, Nat.mul_le_mul_left K hd.2⟩
  exact hdiv.trans (htau_bd.trans (mul_le_mul_of_nonneg_left hinj_sum (by positivity)))

private theorem cubic_weyl_prod_expand (K M q : ℕ) (hM : 1 ≤ M) (hq : 1 ≤ q) :
    (M : ℝ) * ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * (5 * (M : ℝ) + 4 * (q : ℝ))) ≤
      (5 * (K : ℝ) + 5) * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hexp : (M : ℝ) * ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * (5 * (M : ℝ) + 4 * (q : ℝ))) =
      5 * (K : ℝ) * ((M : ℝ) ^ 4 / (q : ℝ)) + 4 * (K : ℝ) * (M : ℝ) ^ 3 +
        5 * (M : ℝ) ^ 2 + 4 * (M : ℝ) * (q : ℝ) := by
    field_simp
    ring
  have hrhs : (5 * (K : ℝ) + 5) * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) =
      (5 * (K : ℝ) + 5) * ((M : ℝ) ^ 4 / (q : ℝ)) + (5 * (K : ℝ) + 5) * (M : ℝ) ^ 3 +
        (5 * (K : ℝ) + 5) * ((M : ℝ) * (q : ℝ)) := by
    field_simp
  rw [hexp, hrhs]
  have hM23 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith [sq_nonneg (M : ℝ)]
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h1 : 5 * (K : ℝ) * ((M : ℝ) ^ 4 / (q : ℝ)) ≤ (5 * (K : ℝ) + 5) * ((M : ℝ) ^ 4 / (q : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 4 * (K : ℝ) * (M : ℝ) ^ 3 + 5 * (M : ℝ) ^ 2 ≤ (5 * (K : ℝ) + 5) * (M : ℝ) ^ 3 := by
    nlinarith [pow_nonneg hMpos.le 3]
  have h3 : 4 * (M : ℝ) * (q : ℝ) ≤ (5 * (K : ℝ) + 5) * ((M : ℝ) * (q : ℝ)) := by
    have : (4 : ℝ) ≤ 5 * (K : ℝ) + 5 := by linarith
    nlinarith [mul_pos hMpos hqpos]
  linarith

/-- Complete-interval cubic Weyl fourth-power bound:
if `|θ - a/q| ≤ 1/q^2` with `gcd(|a|, q) = 1`, then
`‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤ C * M^ε * M^4 * (1/q + 1/M + q/M^3)`. -/
theorem cubic_weyl_fourth_pow (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ θ : ℝ,
      ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, Nat.Coprime a.natAbs q →
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤
        C * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by
  obtain ⟨Ctau, hCtau, Htau⟩ := divisor_sq_cube_uniform (ε / 2) (by positivity)
  let K : ℕ := 6 * (P.coeff 3).natAbs
  let Clog : ℝ := max 1 ((6 / ε) * (2 : ℝ) ^ (ε / 6))
  have hClog1 : 1 ≤ Clog := le_max_left _ _
  have hClog_pos : 0 < Clog := lt_of_lt_of_le zero_lt_one hClog1
  let C : ℝ := 16 * Ctau * Clog * (5 * (K : ℝ) + 5) + 10
  have hCpos : 0 < C := by unfold C; positivity
  refine ⟨C, hCpos, ?_⟩
  intro M hM θ q hq a haq happrox
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMe : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have hMe2 : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) := Real.one_le_rpow hM1 (by positivity)
  have hMe_sq : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos, add_halves]
  by_cases hqbig : M ^ 3 ≤ q
  · -- When `q ≥ M^3`, the trivial bound `‖S‖ ≤ M` already suffices since `q / M^3 ≥ 1`.
    have htriv : ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ (M : ℝ) := by
      calc
        ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖
            ≤ ∑ n ∈ Icc 1 M, ‖phaseExp (evalPhase P) θ n‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Icc 1 M, (1 : ℝ) := by
              refine sum_congr rfl fun n _ => ?_
              unfold phaseExp
              have h : 2 * (Real.pi : ℂ) * Complex.I * ((evalPhase P n : ℤ) : ℂ) * (θ : ℂ) =
                  2 * (Real.pi : ℂ) * Complex.I * (((evalPhase P n : ℝ) * θ : ℝ) : ℂ) := by
                push_cast; ring
              rw [h, norm_exp_two_pi_I]
        _ = (M : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
              have : M + 1 - 1 = M := by omega
              rw [this]
    have h4 : ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤ (M : ℝ) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) htriv 4
    have hqM3 : (1 : ℝ) ≤ (q : ℝ) / (M : ℝ) ^ 3 := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hqbig
    have hsum1 : (1 : ℝ) ≤ 1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3 := by
      linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
    have hC1 : (1 : ℝ) ≤ C := by unfold C; linarith [show 0 ≤ 16 * Ctau * Clog * (5 * (K : ℝ) + 5) by positivity]
    have hfac : (1 : ℝ) ≤ C * (M : ℝ) ^ ε := one_le_mul_of_one_le_of_one_le hC1 hMe
    calc
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤ (M : ℝ) ^ 4 := h4
      _ ≤ (C * (M : ℝ) ^ ε) * (M : ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) hfac
      _ ≤ C * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) :=
            le_mul_of_one_le_right (by positivity) hsum1
  · -- Main regime: `1 ≤ q < M^3`.
    have hqlt : q ≤ M ^ 3 := by omega
    have htwice := cubic_weyl_twice_diff P hP M θ
    have hsum_hk :
        ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
            linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) ≤
          Ctau * (M : ℝ) ^ (ε / 2) * ∑ m ∈ Icc 1 (K * M ^ 2), linCap (M : ℝ) ((m : ℝ) * θ) :=
      cubic_weyl_double_sum_le P hP M hM θ Ctau ε hCtau (Htau M hM)
    have hrat := linCap_rational_sum_bound (M : ℝ) θ (Nat.cast_nonneg M) (K * M ^ 2) q hq a haq happrox
    have hlog_bd : Real.log (2 * (q : ℝ)) ≤ Clog * (M : ℝ) ^ (ε / 2) := by
      have h1 : Real.log (2 * (q : ℝ)) ≤ Real.log (2 * (M : ℝ) ^ 3) := by
        apply Real.log_le_log (by positivity)
        have : (q : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hqlt
        linarith
      have h2 := log_two_mul_cube_le ε hε M hM
      have h3 : (6 / ε) * (2 : ℝ) ^ (ε / 6) ≤ Clog := le_max_right _ _
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
    let L : ℝ := Clog * (M : ℝ) ^ (ε / 2)
    have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hClog1 hMe2
    have hrat_L : ∑ m ∈ Icc 1 (K * M ^ 2), linCap (M : ℝ) ((m : ℝ) * θ) ≤
        (((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * ((5 * (M : ℝ) + 4 * (q : ℝ)) * L) := by
      have h1 : 5 * (M : ℝ) + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) ≤
          (5 * (M : ℝ) + 4 * (q : ℝ)) * L := by
        have hM5 : 5 * (M : ℝ) ≤ 5 * (M : ℝ) * L := le_mul_of_one_le_right (by positivity) hL1
        have hq4 : 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) ≤ 4 * (q : ℝ) * L :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        linarith
      have hcast : ((K * M ^ 2 : ℕ) : ℝ) = (K : ℝ) * (M : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at hrat
      exact hrat.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hprod_expand := cubic_weyl_prod_expand K M q (by omega) hq
    have hMe_nn : 0 ≤ (M : ℝ) ^ ε := by positivity
    have hmain_term :
        16 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
            linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) ≤
          16 * Ctau * Clog * (5 * (K : ℝ) + 5) * (M : ℝ) ^ ε * (M : ℝ) ^ 4 *
            (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by
      have hrearr :
          16 * (M : ℝ) * (Ctau * (M : ℝ) ^ (ε / 2) *
              ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * ((5 * (M : ℝ) + 4 * (q : ℝ)) * L))) =
          16 * Ctau * Clog * (M : ℝ) ^ ε *
              ((M : ℝ) * ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * (5 * (M : ℝ) + 4 * (q : ℝ)))) := by
        unfold L
        rw [← hMe_sq]
        ring
      calc
        16 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ)
            ≤ 16 * (M : ℝ) * (Ctau * (M : ℝ) ^ (ε / 2) *
                ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * ((5 * (M : ℝ) + 4 * (q : ℝ)) * L))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hsum_hk.trans (mul_le_mul_of_nonneg_left hrat_L (by positivity))
        _ = 16 * Ctau * Clog * (M : ℝ) ^ ε *
              ((M : ℝ) * ((((K : ℝ) * (M : ℝ) ^ 2) / (q : ℝ) + 1) * (5 * (M : ℝ) + 4 * (q : ℝ)))) := hrearr
        _ ≤ 16 * Ctau * Clog * (M : ℝ) ^ ε *
              ((5 * (K : ℝ) + 5) * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_left hprod_expand (by positivity)
        _ = 16 * Ctau * Clog * (5 * (K : ℝ) + 5) * (M : ℝ) ^ ε * (M : ℝ) ^ 4 *
              (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by ring
    have hdiag_term :
        10 * (M : ℝ) ^ 3 ≤
          10 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by
      have h1 : 10 * (M : ℝ) ^ 3 = 10 * (M : ℝ) ^ 4 * (1 / (M : ℝ)) := by field_simp
      have h2 : 1 / (M : ℝ) ≤ 1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3 := by
        linarith [div_nonneg zero_le_one hqpos.le, div_nonneg hqpos.le (pow_nonneg hMpos.le 3)]
      have h10M4 : 0 ≤ 10 * (M : ℝ) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hMpos.le 4)
      have h3 : 10 * (M : ℝ) ^ 4 ≤ 10 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 := by
        have := le_mul_of_one_le_right h10M4 hMe
        linarith
      calc
        10 * (M : ℝ) ^ 3 = 10 * (M : ℝ) ^ 4 * (1 / (M : ℝ)) := h1
        _ ≤ 10 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (div_nonneg zero_le_one hMpos.le)
        _ ≤ 10 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hMe_nn) (pow_nonneg hMpos.le 4))
    calc
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4
          ≤ 10 * (M : ℝ) ^ 3 +
              16 * (M : ℝ) * ∑ h ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
                linCap (M : ℝ) (6 * (P.coeff 3 : ℝ) * (h : ℝ) * (k : ℝ) * θ) := htwice
      _ ≤ 10 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) +
            16 * Ctau * Clog * (5 * (K : ℝ) + 5) * (M : ℝ) ^ ε * (M : ℝ) ^ 4 *
              (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := add_le_add hdiag_term hmain_term
      _ = C * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := by
            unfold C; ring

/-- Minor-arc pointwise bound `M^(3/4 + ε)` for a rational approximation with `M ≤ q ≤ M^2`. -/
theorem cubic_weyl_minor_arc_of_approx (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ θ : ℝ,
      ∀ q : ℕ, M ≤ q → q ≤ M ^ 2 → ∀ a : ℤ, Nat.Coprime a.natAbs q →
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ C * (M : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨C4, hC4, H4⟩ := cubic_weyl_fourth_pow P hP (4 * ε) (by positivity)
  refine ⟨(3 * C4) ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro M hM θ q hMq hqM2 a haq happrox
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have h4 := H4 M hM θ q hq1 a haq happrox
  have h1q : 1 / (q : ℝ) ≤ 1 / (M : ℝ) :=
    one_div_le_one_div_of_le hMpos (by exact_mod_cast hMq)
  have hqM3 : (q : ℝ) / (M : ℝ) ^ 3 ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have hle : (q : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hqM2
    nlinarith [hMpos]
  have hbracket : 1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3 ≤ 3 / (M : ℝ) := by
    have : 1 / (M : ℝ) + 1 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
    linarith
  have hpow4 : ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤
      ((3 * C4) ^ (1 / 4 : ℝ) * (M : ℝ) ^ ((3 / 4 : ℝ) + ε)) ^ 4 := by
    have hrhs : ((3 * C4) ^ (1 / 4 : ℝ) * (M : ℝ) ^ ((3 / 4 : ℝ) + ε)) ^ 4 =
        C4 * (M : ℝ) ^ (4 * ε) * (M : ℝ) ^ 4 * (3 / (M : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * C4),
        ← Real.rpow_mul hMpos.le]
      have h1 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      have h2 : ((3 / 4 : ℝ) + ε) * ((4 : ℕ) : ℝ) = 3 + 4 * ε := by push_cast; ring
      rw [h1, Real.rpow_one, h2, Real.rpow_add hMpos,
        show (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (M : ℝ) 3]
      field_simp
    rw [hrhs]
    exact h4.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hpow4

/-- Fourth-power Weyl bound outside the hyperbolic major arcs `inHypArc M Q`,
using Dirichlet's approximation theorem. -/
theorem cubic_weyl_outside_hypArc_fourth_pow (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ Q : ℝ, 1 ≤ Q → Q ≤ (M : ℝ) →
      ∀ θ : ℝ, ¬ inHypArc M Q θ →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤
        C * (M : ℝ) ^ ε * (M : ℝ) ^ 4 / Q := by
  obtain ⟨C0, hC0, H0⟩ := cubic_weyl_fourth_pow P hP ε hε
  refine ⟨5 * C0, by positivity, ?_⟩
  intro M hM Q hQ1 hQM θ hnot
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hQpos : 0 < Q := by linarith
  let N : ℕ := Nat.floor (2 * (M : ℝ) ^ 3 / Q)
  have hNpos : 0 < N := by
    unfold N
    rw [Nat.floor_pos, le_div_iff₀ hQpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith [sq_nonneg (M : ℝ)]
  obtain ⟨r, hrapprox, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hNpos
  let q : ℕ := r.den
  let a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have haq : Nat.Coprime a.natAbs q := r.reduced
  have hrcast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
  rw [hrcast] at hrapprox
  have hN1 : 2 * (M : ℝ) ^ 3 / Q < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrden
  have happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    refine hrapprox.trans ?_
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hqpos.le)
  have hq_upper : (q : ℝ) ≤ 2 * (M : ℝ) ^ 3 / Q :=
    hq_le_N.trans (Nat.floor_le (by positivity))
  have hq_lower : Q / 2 < (q : ℝ) := by
    by_contra hle
    have hle' : (q : ℝ) ≤ Q / 2 := le_of_not_gt hle
    apply hnot
    refine ⟨q, hq1, by linarith, a, ?_⟩
    have herr : (q : ℝ) * (M : ℝ) ^ 3 * |θ - (a : ℝ) / (q : ℝ)| ≤ Q / 2 := by
      have hmul : (q : ℝ) * |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hrapprox hqpos.le
        have heq : (q : ℝ) * (1 / (((N : ℝ) + 1) * (q : ℝ))) = 1 / ((N : ℝ) + 1) := by
          field_simp
        linarith
      have hinv : 1 / ((N : ℝ) + 1) ≤ Q / (2 * (M : ℝ) ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_iff₀ hQpos).mp hN1
        linarith
      have hcomb := hmul.trans hinv
      have h2 := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 3)
      have heq1 : (q : ℝ) * |θ - (a : ℝ) / (q : ℝ)| * (M : ℝ) ^ 3 =
          (q : ℝ) * (M : ℝ) ^ 3 * |θ - (a : ℝ) / (q : ℝ)| := by ring
      have heq2 : Q / (2 * (M : ℝ) ^ 3) * (M : ℝ) ^ 3 = Q / 2 := by field_simp
      linarith
    linarith
  have h4 := H0 M hM θ q hq1 a haq happrox
  have h1q : 1 / (q : ℝ) ≤ 2 / Q := by
    rw [div_le_div_iff₀ hqpos hQpos]
    linarith
  have h1M : 1 / (M : ℝ) ≤ 1 / Q := one_div_le_one_div_of_le hQpos hQM
  have hqM3 : (q : ℝ) / (M : ℝ) ^ 3 ≤ 2 / Q := by
    rw [div_le_div_iff₀ (by positivity) hQpos]
    have := (le_div_iff₀ hQpos).mp hq_upper
    linarith
  have hbracket : 1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3 ≤ 5 / Q := by
    have : 2 / Q + 1 / Q + 2 / Q = 5 / Q := by ring
    linarith
  calc
    ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4
        ≤ C0 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ 3) := h4
    _ ≤ C0 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * (5 / Q) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = 5 * C0 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 / Q := by ring

/-- Pointwise Weyl bound `M^(1 + ε) * Q^(-1/4)` outside the hyperbolic major arcs `inHypArc M Q`. -/
theorem cubic_weyl_outside_hypArc (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ Q : ℝ, 1 ≤ Q → Q ≤ (M : ℝ) →
      ∀ θ : ℝ, ¬ inHypArc M Q θ →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤
        C * (M : ℝ) ^ ε * (M : ℝ) * Q ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C4, hC4, H4⟩ := cubic_weyl_outside_hypArc_fourth_pow P hP (4 * ε) (by positivity)
  refine ⟨C4 ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hC4 _, ?_⟩
  intro M hM Q hQ1 hQM θ hnot
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hQpos : 0 < Q := by linarith
  have h4 := H4 M hM Q hQ1 hQM θ hnot
  have hpow4 : ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ^ 4 ≤
      (C4 ^ (1 / 4 : ℝ) * (M : ℝ) ^ ε * (M : ℝ) * Q ^ (-(1 / 4 : ℝ))) ^ 4 := by
    have hrhs : (C4 ^ (1 / 4 : ℝ) * (M : ℝ) ^ ε * (M : ℝ) * Q ^ (-(1 / 4 : ℝ))) ^ 4 =
        C4 * (M : ℝ) ^ (4 * ε) * (M : ℝ) ^ 4 / Q := by
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (C4 ^ (1 / 4 : ℝ)), ← Real.rpow_mul hC4.le,
        ← Real.rpow_natCast ((M : ℝ) ^ ε), ← Real.rpow_mul hMpos.le,
        ← Real.rpow_natCast (Q ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul hQpos.le]
      have h1 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      have h2 : ε * ((4 : ℕ) : ℝ) = 4 * ε := by push_cast; ring
      have h3 : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      rw [h1, Real.rpow_one, h2, h3, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hrhs]
    exact h4
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hpow4

/-- Minor-arc pointwise bound `M^(3/4 + ε)` outside the hyperbolic major arcs `inHypArc M M`. -/
theorem cubic_weyl_minor_arc (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ θ : ℝ, ¬ inHypArc M (M : ℝ) θ →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ C * (M : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC, H⟩ := cubic_weyl_outside_hypArc P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM θ hnot
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have h := H M hM (M : ℝ) hM1 le_rfl θ hnot
  have heq : C * (M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) =
      C * (M : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
    have hpow : (M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) = (M : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
      have h1 : (M : ℝ) ^ ε * (M : ℝ) = (M : ℝ) ^ (ε + 1) := by
        rw [Real.rpow_add hMpos, Real.rpow_one]
      rw [h1, ← Real.rpow_add hMpos]
      congr 1
      ring
    calc
      C * (M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ))
          = C * ((M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = C * (M : ℝ) ^ ((3 / 4 : ℝ) + ε) := by rw [hpow]
  rwa [heq] at h


private noncomputable def e1 (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private theorem e1_zero : e1 0 = 1 := by
  simp [e1]

private theorem e1_add (x y : ℝ) : e1 (x + y) = e1 x * e1 y := by
  unfold e1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem e1_sub (x y : ℝ) : e1 (x - y) = e1 x * (starRingEnd ℂ) (e1 y) := by
  unfold e1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem e1_int (k : ℤ) : e1 (k : ℝ) = 1 := by
  unfold e1
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem e1_add_int (x : ℝ) (k : ℤ) : e1 (x + (k : ℝ)) = e1 x := by
  rw [e1_add, e1_int, mul_one]

private theorem e1_nat_mul (n : ℕ) (x : ℝ) : e1 ((n : ℝ) * x) = (e1 x) ^ n := by
  unfold e1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem norm_e1 (x : ℝ) : ‖e1 x‖ = 1 := by
  unfold e1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem re_e1 (x : ℝ) : (e1 x).re = Real.cos (2 * Real.pi * x) := by
  unfold e1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem im_e1 (x : ℝ) : (e1 x).im = Real.sin (2 * Real.pi * x) := by
  unfold e1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

private theorem norm_sq_sum_e1 (R : Finset ℝ) (n : ℤ) :
    ((‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ R, ∑ β ∈ R, e1 ((n : ℝ) * (α - β)) := by
  have h1 : ((‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      (∑ α ∈ R, e1 ((n : ℝ) * α)) * (starRingEnd ℂ) (∑ β ∈ R, e1 ((n : ℝ) * β)) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [h1, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [show (n : ℝ) * (α - β) = (n : ℝ) * α - (n : ℝ) * β by ring, e1_sub]

private theorem e1_eq_one_iff (x : ℝ) : e1 x = 1 ↔ ∃ m : ℤ, x = m := by
  constructor
  · intro h
    unfold e1 at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hx : (x : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hm
    exact ⟨m, Complex.ofReal_injective hx⟩
  · rintro ⟨m, rfl⟩
    exact e1_int m

private theorem sum_e1_div_eq (q : ℕ) (hq : 1 ≤ q) (n : ℤ) :
    (∑ r ∈ Finset.range q, e1 (-((n : ℝ) * (r : ℝ)) / (q : ℝ))) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  let ζ : ℂ := e1 (-(n : ℝ) / (q : ℝ))
  have hpow : ∀ r : ℕ, e1 (-((n : ℝ) * (r : ℝ)) / (q : ℝ)) = ζ ^ r := by
    intro r
    rw [show -((n : ℝ) * (r : ℝ)) / (q : ℝ) = (r : ℝ) * (-(n : ℝ) / (q : ℝ)) by ring]
    exact e1_nat_mul r _
  simp_rw [hpow]
  by_cases hdvd : (q : ℤ) ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, hk⟩ := hdvd
    have hζ : ζ = 1 := by
      rw [show ζ = e1 ((-k : ℤ) : ℝ) by
        unfold ζ
        congr 1
        have hk' : (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [hk']
        push_cast
        field_simp [hqpos.ne']]
      exact e1_int (-k)
    simp [hζ]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (e1_eq_one_iff _).mp h1
      have hmul : -(n : ℝ) = (m : ℝ) * (q : ℝ) := by
        exact (div_eq_iff hqpos.ne').mp hm
      have hmulz : -n = m * (q : ℤ) := by exact_mod_cast hmul
      exact hdvd ⟨-m, by linarith⟩
    rw [geom_sum_eq hζ_ne]
    have hζq : ζ ^ q = 1 := by
      rw [← e1_nat_mul]
      have harg : (q : ℝ) * (-(n : ℝ) / (q : ℝ)) = ((-n : ℤ) : ℝ) := by
        push_cast
        field_simp [hqpos.ne']
      rw [harg]
      exact e1_int (-n)
    rw [hζq, sub_self, zero_div]

/-- Unnormalized Fejér kernel `‖∑_{h=0}^{H-1} e(h x)‖^2`. -/
private noncomputable def fejerSum (H : ℕ) (x : ℝ) : ℝ :=
  ‖∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)‖ ^ 2

private theorem fejerSum_nonneg (H : ℕ) (x : ℝ) : 0 ≤ fejerSum H x := by
  unfold fejerSum; positivity

private theorem fejerSum_zero (H : ℕ) : fejerSum H 0 = (H : ℝ) ^ 2 := by
  unfold fejerSum
  simp [e1_zero]

private theorem fejerSum_add_int (H : ℕ) (x : ℝ) (k : ℤ) :
    fejerSum H (x + (k : ℝ)) = fejerSum H x := by
  unfold fejerSum
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_add]
  have hk : ((h : ℝ) * (k : ℝ)) = (((h : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
  rw [hk]
  exact e1_add_int _ _

private theorem fejerSum_fourier (H : ℕ) (x : ℝ) :
    ((fejerSum H x : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ), (((H : ℤ) - |n| : ℤ) : ℂ) * e1 ((n : ℝ) * x) := by
  unfold fejerSum
  have hexp : ((‖∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, e1 ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    have h1 : ((‖∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
        (∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)) *
        (starRingEnd ℂ) (∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)) := by
      rw [Complex.mul_conj']
      push_cast
      rfl
    rw [h1, map_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← e1_sub]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hmaps : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2
    rw [Finset.mem_Ioo]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (f := fun n : ℤ => e1 ((n : ℝ) * x)) hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Finset.mem_Ioo] at hn
  have hcard : ((Finset.range H ×ˢ Finset.range H).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = n)).card = H - n.natAbs := by
    rw [← Finset.card_range (H - n.natAbs)]
    by_cases h0 : 0 ≤ n
    · refine Finset.card_nbij' (fun p => p.2) (fun t => (t + n.natAbs, t)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Prod.ext (by dsimp; omega) rfl
      · intro t _
        rfl
    · refine Finset.card_nbij' (fun p => p.1) (fun t => (t, t + n.natAbs)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Prod.ext rfl (by dsimp; omega)
      · intro t _
        rfl
  rw [hcard]
  have hnat : ((H - n.natAbs : ℕ) : ℤ) = (H : ℤ) - |n| := by
    have hle : n.natAbs ≤ H := by omega
    rw [Nat.cast_sub hle, Int.natCast_natAbs]
  exact_mod_cast hnat

private theorem fejerSum_ge_near_zero (H : ℕ) (hH : 1 ≤ H) (x : ℝ)
    (hx : |x| ≤ 1 / (6 * (H : ℝ))) :
    ((H : ℝ) ^ 2) / 4 ≤ fejerSum H x := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hre : (H : ℝ) / 2 ≤ (∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)).re := by
    rw [Complex.re_sum]
    calc
      (H : ℝ) / 2 = ∑ _h ∈ Finset.range H, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ Finset.range H, (e1 ((h : ℝ) * x)).re := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [re_e1, ← Real.cos_abs]
        have hh_le : (h : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hh).le
        have habs : |2 * Real.pi * ((h : ℝ) * x)| ≤ Real.pi / 3 := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg h)]
          calc
            2 * Real.pi * ((h : ℝ) * |x|) ≤ 2 * Real.pi * ((H : ℝ) * (1 / (6 * (H : ℝ)))) := by
              gcongr
            _ = Real.pi / 3 := by field_simp [hHpos.ne']; ring
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) habs
        rw [Real.cos_pi_div_three] at hcos
        exact hcos
  have hnorm : (H : ℝ) / 2 ≤ ‖∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)‖ :=
    hre.trans (Complex.re_le_norm _)
  have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
  unfold fejerSum
  linarith

private theorem fejerSum_le_far (H : ℕ) (x : ℝ) (hx0 : 0 < |x|) (hx1 : |x| ≤ 1 / 2) :
    fejerSum H x ≤ 1 / (4 * x ^ 2) := by
  have hne : e1 x ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := (e1_eq_one_iff x).mp h1
    subst hm
    have hmz : m ≠ 0 := by
      intro h0
      subst h0
      simp at hx0
    have hge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmz
    linarith
  have hgeom : (∑ h ∈ Finset.range H, e1 ((h : ℝ) * x)) = ((e1 x) ^ H - 1) / (e1 x - 1) := by
    simp_rw [e1_nat_mul]
    exact geom_sum_eq hne H
  have hnum : ‖(e1 x) ^ H - 1‖ ≤ 2 := by
    calc
      ‖(e1 x) ^ H - 1‖ ≤ ‖(e1 x) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e1 x‖ ^ H + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_e1, one_pow]; norm_num
  have hden_eq : ‖e1 x - 1‖ ^ 2 = 4 * Real.sin (Real.pi * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      re_e1, im_e1]
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * x)
    have h2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
      linarith
    nlinarith
  have hjordan : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    have h0 : 0 ≤ Real.pi * |x| := by positivity
    have hpi2 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 hpi2
    have hsimp : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp] at hsin
    have habs_sin : Real.sin (Real.pi * |x|) = |Real.sin (Real.pi * x)| := by
      rcases le_or_gt 0 x with hxge | hxlt
      · have hnn : 0 ≤ Real.sin (Real.pi * x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by rw [abs_of_nonneg hxge] at hpi2; linarith [Real.pi_pos])
        rw [abs_of_nonneg hxge, abs_of_nonneg hnn]
      · have hnp : Real.sin (Real.pi * x) ≤ 0 := by
          have hpos : 0 ≤ Real.sin (Real.pi * (-x)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by rw [abs_of_neg hxlt] at hpi2; linarith [Real.pi_pos])
          rw [mul_neg, Real.sin_neg] at hpos
          linarith
        rw [abs_of_neg hxlt, mul_neg, Real.sin_neg, abs_of_nonpos hnp]
    linarith
  have hden_lb : 16 * x ^ 2 ≤ ‖e1 x - 1‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith
  have hx2pos : 0 < x ^ 2 := by
    have : x ≠ 0 := abs_pos.mp hx0
    positivity
  unfold fejerSum
  rw [hgeom, norm_div, div_pow]
  have hnum_sq : ‖(e1 x) ^ H - 1‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnum 2
    linarith
  calc
    ‖(e1 x) ^ H - 1‖ ^ 2 / ‖e1 x - 1‖ ^ 2
        ≤ 4 / (16 * x ^ 2) := div_le_div₀ (by positivity) hnum_sq (by positivity) hden_lb
    _ = 1 / (4 * x ^ 2) := by ring

private theorem sum_inv_sq_le_two (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hstrong : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h0 : n = 0
        · subst h0; norm_num
        · have hn1 : 1 ≤ n := by omega
          have hstep : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hstep, Finset.sum_insert (by simp)]
          have hih := ih hn1
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
          have hdiff : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            push_cast
            have h1 : 0 < (n : ℝ) + 1 := by linarith
            rw [div_sub_div _ _ hnpos.ne' h1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
    have h := hstrong m (by omega)
    linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]

private theorem fejer_large_sieve_half (N L : ℕ) (hN : 1 ≤ N) (hL : 2 * L ≤ N)
    (S : Finset ℝ)
    (hdiam : ∀ α ∈ S, ∀ β ∈ S, |α - β| < 1 / 2)
    (hsep : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → (1 : ℝ) / (N : ℝ) ≤ |α - β|) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 ≤
      4 * (N : ℝ) * (S.card : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- Step 1: Dominate the flat sum on `[-L, L]` by the triangular Fejér weights on `(-N, N)`.
  have hsub : Finset.Icc (-(L : ℤ)) (L : ℤ) ⊆ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ioo]
    omega
  have hdom : ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 ≤
      (2 / (N : ℝ)) * ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((N : ℤ) - |n| : ℤ) : ℝ) * ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hle1 : ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (2 / (N : ℝ)) * ((((N : ℤ) - |n| : ℤ) : ℝ) * ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hw : (N : ℝ) / 2 ≤ (((N : ℤ) - |n| : ℤ) : ℝ) := by
        have hnz : 2 * |n| ≤ (N : ℤ) := by
          have : |n| ≤ (L : ℤ) := abs_le.mpr hn
          omega
        have hnr : 2 * (|n| : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnz
        push_cast
        linarith
      have h1 : (1 : ℝ) ≤ (2 / (N : ℝ)) * (((N : ℤ) - |n| : ℤ) : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hNpos]
        linarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    refine hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_)
    rw [Finset.mem_Ioo] at hn
    have hnn : (0 : ℝ) ≤ (((N : ℤ) - |n| : ℤ) : ℝ) := by
      have : |n| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast (sub_nonneg.mpr this)
    positivity
  -- Step 2: Evaluate the Fejér-weighted sum in physical space.
  have hid : ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
      (((N : ℤ) - |n| : ℤ) : ℝ) * ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 =
      ∑ α ∈ S, ∑ β ∈ S, fejerSum N (α - β) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    calc
      ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (((N : ℤ) - |n| : ℤ) : ℂ) * ((‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ)
          = ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              (((N : ℤ) - |n| : ℤ) : ℂ) * ∑ α ∈ S, ∑ β ∈ S, e1 ((n : ℝ) * (α - β)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_sq_sum_e1]
      _ = ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∑ α ∈ S, ∑ β ∈ S, (((N : ℤ) - |n| : ℤ) : ℂ) * e1 ((n : ℝ) * (α - β)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ α ∈ S, ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∑ β ∈ S, (((N : ℤ) - |n| : ℤ) : ℂ) * e1 ((n : ℝ) * (α - β)) := Finset.sum_comm
      _ = ∑ α ∈ S, ∑ β ∈ S, ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            (((N : ℤ) - |n| : ℤ) : ℂ) * e1 ((n : ℝ) * (α - β)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α ∈ S, ∑ β ∈ S, ((fejerSum N (α - β) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            exact (fejerSum_fourier N (α - β)).symm
  -- Step 3: Sort `S` to bound each row `∑ β ∈ S, fejerSum N (α - β) ≤ 2 * N^2`.
  let Ls := S.sort (· ≤ ·)
  have hsorted : Ls.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : Ls.Nodup := S.sort_nodup (· ≤ ·)
  have hstep_sep : ∀ (i j : ℕ) (hi : i < Ls.length) (hj : j < Ls.length), i < j →
      (1 : ℝ) / (N : ℝ) ≤ Ls[j]'hj - Ls[i]'hi := by
    intro i j hi hj hij
    have hiS : Ls[i]'hi ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hjS : Ls[j]'hj ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    have hle : Ls[i]'hi ≤ Ls[j]'hj := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
    have hne : Ls[i]'hi ≠ Ls[j]'hj := fun he => (Nat.ne_of_lt hij)
      (Fin.ext_iff.mp ((List.Nodup.get_inj_iff hnodup).mp (show Ls.get ⟨i, hi⟩ = Ls.get ⟨j, hj⟩ from he)))
    have hs := hsep (Ls[j]'hj) hjS (Ls[i]'hi) hiS hne.symm
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hs
  have hstep_lb : ∀ (a b : ℕ) (ha : a < Ls.length) (hb : b < Ls.length), a ≤ b →
      ((b - a : ℕ) : ℝ) / (N : ℝ) ≤ Ls[b]'hb - Ls[a]'ha := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      by_cases hba : a = b + 1
      · subst hba; simp
      · have h1 := ih (by omega) (by omega)
        have h2 := hstep_sep b (b + 1) (by omega) hb (by omega)
        have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
          have : b + 1 - a = (b - a) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast, add_div]
        linarith
  have hrow : ∀ α ∈ S, ∑ β ∈ S, fejerSum N (α - β) ≤ 2 * (N : ℝ) ^ 2 := by
    intro α hα
    have hα_mem : α ∈ Ls := (S.mem_sort (· ≤ ·)).mpr hα
    obtain ⟨i, hi, hα_eq⟩ := List.mem_iff_getElem.mp hα_mem
    have hsum_eq : ∑ j : Fin Ls.length, fejerSum N (Ls[i]'hi - Ls[j.1]'j.2) =
        ∑ β ∈ S, fejerSum N (α - β) := by
      rw [← hα_eq]
      refine Finset.sum_bij (fun (j : Fin Ls.length) _ => Ls[j.1]'j.2) ?_ ?_ ?_ ?_
      · intro j _; exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem j.2)
      · intro j1 _ j2 _ he
        exact (List.Nodup.get_inj_iff hnodup).mp (show Ls.get j1 = Ls.get j2 from he)
      · intro β hβ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hβ)
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    rw [← hsum_eq]
    have hsplit_fin : (Finset.univ : Finset (Fin Ls.length)) =
        insert ⟨i, hi⟩ ((Finset.univ.filter fun j : Fin Ls.length => j.1 < i) ∪
          (Finset.univ.filter fun j : Fin Ls.length => i < j.1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, Fin.ext_iff, true_iff]
      omega
    have hnotmem : (⟨i, hi⟩ : Fin Ls.length) ∉
        ((Finset.univ.filter fun j : Fin Ls.length => j.1 < i) ∪
          (Finset.univ.filter fun j : Fin Ls.length => i < j.1)) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin Ls.length => j.1 < i)
        (Finset.univ.filter fun j : Fin Ls.length => i < j.1) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    rw [hsplit_fin, Finset.sum_insert hnotmem, Finset.sum_union hdisj, sub_self, fejerSum_zero]
    have hterm_bd : ∀ (j : Fin Ls.length), j.1 ≠ i →
        fejerSum N (Ls[i]'hi - Ls[j.1]'j.2) ≤
          ((N : ℝ) ^ 2 / 4) * (1 / ((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) ^ 2) := by
      intro j hne
      have hiS : Ls[i]'hi ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      have hjS : Ls[j.1]'j.2 ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem j.2)
      have hd : |Ls[i]'hi - Ls[j.1]'j.2| ≤ 1 / 2 := (hdiam _ hiS _ hjS).le
      have hlb : ((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) / (N : ℝ) ≤
          |Ls[i]'hi - Ls[j.1]'j.2| := by
        split_ifs with hlt
        · have h := hstep_lb j.1 i j.2 hi hlt.le
          have hnn : 0 ≤ Ls[i]'hi - Ls[j.1]'j.2 := le_trans (by positivity) h
          rwa [abs_of_nonneg hnn]
        · have h := hstep_lb i j.1 hi j.2 (by omega)
          have hnn : 0 ≤ Ls[j.1]'j.2 - Ls[i]'hi := le_trans (by positivity) h
          rw [abs_sub_comm, abs_of_nonneg hnn]
          exact h
      have hkpos : (0 : ℝ) < ((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) := by
        split_ifs with hlt <;> exact_mod_cast (show 0 < _ by omega)
      have hx0 : 0 < |Ls[i]'hi - Ls[j.1]'j.2| := lt_of_lt_of_le (by positivity) hlb
      have hfar := fejerSum_le_far N (Ls[i]'hi - Ls[j.1]'j.2) hx0 hd
      have hsq_lb : (((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤
          (Ls[i]'hi - Ls[j.1]'j.2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hlb 2
        rwa [sq_abs] at this
      calc
        fejerSum N (Ls[i]'hi - Ls[j.1]'j.2) ≤ 1 / (4 * (Ls[i]'hi - Ls[j.1]'j.2) ^ 2) := hfar
        _ ≤ 1 / (4 * (((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) / (N : ℝ)) ^ 2) := by
          gcongr
        _ = ((N : ℝ) ^ 2 / 4) * (1 / ((if j.1 < i then i - j.1 else j.1 - i : ℕ) : ℝ) ^ 2) := by
          field_simp [hNpos.ne', hkpos.ne']
    have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => j.1 < i),
        fejerSum N (Ls[i]'hi - Ls[j.1]'j.2) ≤ (N : ℝ) ^ 2 / 2 := by
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => j.1 < i),
            fejerSum N (Ls[i]'hi - Ls[j.1]'j.2)
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => j.1 < i),
                ((N : ℝ) ^ 2 / 4) * (1 / ((i - j.1 : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : j.1 < i := (Finset.mem_filter.mp hj).2
              simpa [hlt] using hterm_bd j (Nat.ne_of_lt hlt)
        _ = ((N : ℝ) ^ 2 / 4) * ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => j.1 < i),
              (1 : ℝ) / ((i - j.1 : ℕ) : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((N : ℝ) ^ 2 / 4) * ∑ k ∈ Finset.Icc 1 Ls.length, (1 : ℝ) / (k : ℝ) ^ 2 := by
              gcongr
              have hinj : Set.InjOn (fun j : Fin Ls.length => i - j.1)
                  ↑(Finset.univ.filter (fun j : Fin Ls.length => j.1 < i)) := by
                intro a ha b hb he
                dsimp only at he
                have ha' : a.1 < i := (Finset.mem_filter.mp ha).2
                have hb' : b.1 < i := (Finset.mem_filter.mp hb).2
                ext; omega
              rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hinj]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro k hk
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              have hlt : j.1 < i := (Finset.mem_filter.mp hj).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ ((N : ℝ) ^ 2 / 4) * 2 := by gcongr; exact sum_inv_sq_le_two Ls.length
        _ = (N : ℝ) ^ 2 / 2 := by ring
    have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => i < j.1),
        fejerSum N (Ls[i]'hi - Ls[j.1]'j.2) ≤ (N : ℝ) ^ 2 / 2 := by
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => i < j.1),
            fejerSum N (Ls[i]'hi - Ls[j.1]'j.2)
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => i < j.1),
                ((N : ℝ) ^ 2 / 4) * (1 / ((j.1 - i : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hgt : i < j.1 := (Finset.mem_filter.mp hj).2
              have hnot : ¬ j.1 < i := by omega
              simpa [hnot] using hterm_bd j (Nat.ne_of_gt hgt)
        _ = ((N : ℝ) ^ 2 / 4) * ∑ j ∈ Finset.univ.filter (fun j : Fin Ls.length => i < j.1),
              (1 : ℝ) / ((j.1 - i : ℕ) : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((N : ℝ) ^ 2 / 4) * ∑ k ∈ Finset.Icc 1 Ls.length, (1 : ℝ) / (k : ℝ) ^ 2 := by
              gcongr
              have hinj : Set.InjOn (fun j : Fin Ls.length => j.1 - i)
                  ↑(Finset.univ.filter (fun j : Fin Ls.length => i < j.1)) := by
                intro a ha b hb he
                dsimp only at he
                have ha' : i < a.1 := (Finset.mem_filter.mp ha).2
                have hb' : i < b.1 := (Finset.mem_filter.mp hb).2
                ext; omega
              rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hinj]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro k hk
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              have hgt : i < j.1 := (Finset.mem_filter.mp hj).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ ((N : ℝ) ^ 2 / 4) * 2 := by gcongr; exact sum_inv_sq_le_two Ls.length
        _ = (N : ℝ) ^ 2 / 2 := by ring
    linarith
  -- Step 4: Combine everything.
  have htot : ∑ α ∈ S, ∑ β ∈ S, fejerSum N (α - β) ≤ 2 * (N : ℝ) ^ 2 * (S.card : ℝ) := by
    calc
      ∑ α ∈ S, ∑ β ∈ S, fejerSum N (α - β)
          ≤ ∑ _α ∈ S, (2 * (N : ℝ) ^ 2) := Finset.sum_le_sum hrow
      _ = 2 * (N : ℝ) ^ 2 * (S.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ S, e1 ((n : ℝ) * α)‖ ^ 2
        ≤ (2 / (N : ℝ)) * (∑ α ∈ S, ∑ β ∈ S, fejerSum N (α - β)) := by rwa [hid] at hdom
    _ ≤ (2 / (N : ℝ)) * (2 * (N : ℝ) ^ 2 * (S.card : ℝ)) := by gcongr
    _ = 4 * (N : ℝ) * (S.card : ℝ) := by field_simp [hNpos.ne']; ring

/-- Large-sieve `L²` bound on `[-L, L]` for any `1/N`-separated finite set `R ⊆ [0, 1)`. -/
private theorem fejer_large_sieve (N L : ℕ) (hN : 1 ≤ N) (hL : 2 * L ≤ N)
    (R : Finset ℝ)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (N : ℝ) ≤ |α - β|) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 ≤
      8 * (N : ℝ) * (R.card : ℝ) := by
  classical
  let R1 := R.filter fun α => α < 1 / 2
  let R2 := R.filter fun α => 1 / 2 ≤ α
  have hdisj : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : R1 ∪ R2 = R := by
    ext α
    simp only [R1, R2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : α < 1 / 2
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, le_of_not_gt hlt⟩
  have hcard : (R1.card : ℝ) + (R2.card : ℝ) = (R.card : ℝ) := by
    have hnat : R1.card + R2.card = R.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have h1 := fejer_large_sieve_half N L hN hL R1
    (fun α hα β hβ => by
      have ha1 := (Finset.mem_filter.mp hα).2
      have ha0 := (hI α (Finset.mem_filter.mp hα).1).1
      have hb1 := (Finset.mem_filter.mp hβ).2
      have hb0 := (hI β (Finset.mem_filter.mp hβ).1).1
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    (fun α hα β hβ hne => hsep α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1 hne)
  have h2 := fejer_large_sieve_half N L hN hL R2
    (fun α hα β hβ => by
      have ha0 := (Finset.mem_filter.mp hα).2
      have ha1 := (hI α (Finset.mem_filter.mp hα).1).2
      have hb0 := (Finset.mem_filter.mp hβ).2
      have hb1 := (hI β (Finset.mem_filter.mp hβ).1).2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    (fun α hα β hβ hne => hsep α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1 hne)
  have hsplit : ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 ≤
      2 * (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ R1, e1 ((n : ℝ) * α)‖ ^ 2) +
      2 * (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ R2, e1 ((n : ℝ) * α)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← hunion, Finset.sum_union hdisj]
    have htri := norm_add_le (∑ α ∈ R1, e1 ((n : ℝ) * α)) (∑ α ∈ R2, e1 ((n : ℝ) * α))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖∑ α ∈ R1, e1 ((n : ℝ) * α)‖ - ‖∑ α ∈ R2, e1 ((n : ℝ) * α)‖)]
  nlinarith

/-!
## Part 5: Smooth major-arc kernel and hyperbolic major-arc edge count bound
-/

/-- Maximum divisor count `max_{1 ≤ m ≤ N} τ(m)`. -/
def maxDivisor (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup fun m => m.divisors.card

theorem one_le_maxDivisor {N : ℕ} (hN : 1 ≤ N) : 1 ≤ maxDivisor N := by
  unfold maxDivisor
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hle : (1 : ℕ).divisors.card ≤ (Finset.Icc 1 N).sup fun m => m.divisors.card :=
    Finset.le_sup (f := fun m : ℕ => m.divisors.card) hmem
  simpa using hle

theorem divisors_card_le_maxDivisor {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    m.divisors.card ≤ maxDivisor N := by
  unfold maxDivisor
  exact Finset.le_sup (f := fun k : ℕ => k.divisors.card) (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

/-- Uniform subpolynomial bound `max_{1 ≤ m ≤ M^3} τ(m) ≤ C M^ε`. -/
theorem uniform_maxDivisor (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → (maxDivisor (M ^ 3) : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C, hC, H⟩ := GoldbachCircleToolkit.divisor_card_le_rpow (δ := ε / 3) (by positivity)
  refine ⟨C, hC, fun M hM => ?_⟩
  have hne : (Finset.Icc 1 (M ^ 3)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 3 M hM⟩⟩
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun t : ℕ => t.divisors.card)
  unfold maxDivisor
  rw [heq]
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmle : m ≤ M ^ 3 := (Finset.mem_Icc.mp hm).2
  have hbd := H m hm1
  have hmono : (m : ℝ) ^ (ε / 3) ≤ ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmle) (by positivity)
  have hpow : (((M ^ 3 : ℕ) : ℝ)) ^ (ε / 3) = (M : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    norm_num
    ring
  calc
    (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ (ε / 3) := hbd
    _ ≤ C * (((M ^ 3 : ℕ) : ℝ)) ^ (ε / 3) := mul_le_mul_of_nonneg_left hmono hC.le
    _ = C * (M : ℝ) ^ ε := by rw [hpow]

private noncomputable def smoothArcKernel (Qnat : ℕ) (Hq : ℕ → ℕ) (θ : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Qnat, ∑ r ∈ Finset.range q,
    fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2)

private noncomputable def smoothArcCoeff (Qnat : ℕ) (Hq : ℕ → ℕ) (n : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Qnat).filter (fun q : ℕ => (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ)),
    (q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2)

private theorem smoothArcKernel_nonneg (Qnat : ℕ) (Hq : ℕ → ℕ) (θ : ℝ) :
    0 ≤ smoothArcKernel Qnat Hq θ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (fejerSum_nonneg _ _) (sq_nonneg _)

private theorem smoothArcKernel_fourier (Qnat L : ℕ) (Hq : ℕ → ℕ)
    (hHqL : ∀ q ∈ Finset.Icc 1 Qnat, Hq q ≤ L) (θ : ℝ) :
    ((smoothArcKernel Qnat Hq θ : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (smoothArcCoeff Qnat Hq n : ℂ) * e1 ((n : ℝ) * θ) := by
  unfold smoothArcKernel
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hq_expand : ∀ q ∈ Finset.Icc 1 Qnat,
      (∑ r ∈ Finset.range q, ((fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) / ((Hq q : ℂ) ^ 2)) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (if (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ) then
          (((q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) : ℝ) : ℂ) * e1 ((n : ℝ) * θ)
        else 0) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqL : Hq q ≤ L := hHqL q hq
    have hsub : Finset.Ioo (-(Hq q : ℤ)) (Hq q : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      intro n hn
      rw [Finset.mem_Ioo] at hn
      rw [Finset.mem_Icc]
      omega
    calc
      ∑ r ∈ Finset.range q, ((fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) / ((Hq q : ℂ) ^ 2)
          = ∑ r ∈ Finset.range q,
              (∑ n ∈ Finset.Ioo (-(Hq q : ℤ)) (Hq q : ℤ),
                ((((Hq q : ℤ) - |n| : ℤ) : ℂ) / ((Hq q : ℂ) ^ 2)) *
                  e1 ((n : ℝ) * θ) * e1 (-((n : ℝ) * (r : ℝ)) / (q : ℝ))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [fejerSum_fourier, Finset.sum_div]
            refine Finset.sum_congr rfl fun n _ => ?_
            have harg : (n : ℝ) * (θ - (r : ℝ) / (q : ℝ)) =
                (n : ℝ) * θ + -((n : ℝ) * (r : ℝ)) / (q : ℝ) := by ring
            rw [harg, e1_add]
            ring
      _ = ∑ n ∈ Finset.Ioo (-(Hq q : ℤ)) (Hq q : ℤ),
            ((((Hq q : ℤ) - |n| : ℤ) : ℂ) / ((Hq q : ℂ) ^ 2)) * e1 ((n : ℝ) * θ) *
              ∑ r ∈ Finset.range q, e1 (-((n : ℝ) * (r : ℝ)) / (q : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ n ∈ Finset.Ioo (-(Hq q : ℤ)) (Hq q : ℤ),
            (if (q : ℤ) ∣ n then
              (((q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) : ℝ) : ℂ) * e1 ((n : ℝ) * θ)
            else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sum_e1_div_eq q hq1 n]
            split_ifs
            · rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
                Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast]
              ring
            · simp
      _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (if (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ) then
              (((q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) : ℝ) : ℂ) * e1 ((n : ℝ) * θ)
            else 0) := by
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hlt : |n| < (Hq q : ℤ) := abs_lt.mpr (Finset.mem_Ioo.mp hn)
              simp [hlt]
            · intro n _ hnot
              have hge : ¬ |n| < (Hq q : ℤ) := fun hlt => hnot (Finset.mem_Ioo.mpr (abs_lt.mp hlt))
              simp [hge]
  calc
    ∑ q ∈ Finset.Icc 1 Qnat, ∑ r ∈ Finset.range q,
        ((fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) / ((Hq q : ℂ) ^ 2)
        = ∑ q ∈ Finset.Icc 1 Qnat, ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (if (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ) then
              (((q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) : ℝ) : ℂ) * e1 ((n : ℝ) * θ)
            else 0) := Finset.sum_congr rfl hq_expand
    _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ q ∈ Finset.Icc 1 Qnat,
            (if (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ) then
              (((q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) : ℝ) : ℂ) * e1 ((n : ℝ) * θ)
            else 0) := Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (smoothArcCoeff Qnat Hq n : ℂ) * e1 ((n : ℝ) * θ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold smoothArcCoeff
          rw [← Finset.sum_filter, ← Finset.sum_mul, Complex.ofReal_sum]

private theorem smoothArcKernel_quad (Qnat L : ℕ) (Hq : ℕ → ℕ)
    (hHqL : ∀ q ∈ Finset.Icc 1 Qnat, Hq q ≤ L) (R : Finset ℝ) :
    ∑ α ∈ R, ∑ β ∈ R, smoothArcKernel Qnat Hq (α - β) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        smoothArcCoeff Qnat Hq n * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  calc
    ∑ α ∈ R, ∑ β ∈ R, ((smoothArcKernel Qnat Hq (α - β) : ℝ) : ℂ)
        = ∑ α ∈ R, ∑ β ∈ R, ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (smoothArcCoeff Qnat Hq n : ℂ) * e1 ((n : ℝ) * (α - β)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            smoothArcKernel_fourier Qnat L Hq hHqL (α - β)
    _ = ∑ α ∈ R, ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ β ∈ R,
            (smoothArcCoeff Qnat Hq n : ℂ) * e1 ((n : ℝ) * (α - β)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ α ∈ R, ∑ β ∈ R,
            (smoothArcCoeff Qnat Hq n : ℂ) * e1 ((n : ℝ) * (α - β)) := Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (smoothArcCoeff Qnat Hq n : ℂ) * ((‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_sq_sum_e1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]

open scoped Classical in
/-- Number of ordered pairs `(α, β) ∈ R × R` whose difference lies in `inHypArc M Q`. -/
noncomputable def hypArcEdges (M : ℕ) (Q : ℝ) (R : Finset ℝ) : ℕ :=
  ((R ×ˢ R).filter fun p => inHypArc M Q (p.1 - p.2)).card

/-- Universal hyperbolic major-arc edge count bound for `1/M^3`-separated `R ⊆ [0, 1)`.
Holds for all `M ≥ 1` and all `Q ≥ 1` (without upper restriction on `Q`). Both terms on the
right-hand side — `(Q^2/M^3)|R|^2` (from the zero Fourier mode) and `maxDivisor(M^3) * Q * |R|`
(from nonzero modes with divisor multiplicity) — are sharp in general. -/
theorem hyperbolic_major_arc_edge_bound (M : ℕ) (hM : 1 ≤ M) (Q : ℝ) (hQ : 1 ≤ Q)
    (R : Finset ℝ)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) :
    (hypArcEdges M Q R : ℝ) ≤
      48 * (Q ^ 2 / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2 +
      384 * (maxDivisor (M ^ 3) : ℝ) * Q * (R.card : ℝ) := by
  classical
  let N : ℕ := M ^ 3
  have hN : 1 ≤ N := Nat.one_le_pow 3 M hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNcast : (N : ℝ) = (M : ℝ) ^ 3 := by unfold N; push_cast; rfl
  rw [← hNcast]
  -- Trivial regime `6 * Q > N`: `48 * Q^2 / N > (4/3) * N ≥ 1`, so `|R|^2` is already dominated.
  by_cases hbig : (N : ℝ) < 6 * Q
  · have htriv : (hypArcEdges M Q R : ℝ) ≤ (R.card : ℝ) ^ 2 := by
      have hc : hypArcEdges M Q R ≤ (R ×ˢ R).card := Finset.card_filter_le _ _
      rw [Finset.card_product, ← sq] at hc
      exact_mod_cast hc
    have hcoeff : (1 : ℝ) ≤ 48 * (Q ^ 2 / (N : ℝ)) := by
      rw [← mul_div_assoc, one_le_div hNpos]
      have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have h1 : (R.card : ℝ) ^ 2 ≤ 48 * (Q ^ 2 / (N : ℝ)) * (R.card : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hcoeff
    have h2 : 0 ≤ 384 * (maxDivisor N : ℝ) * Q * (R.card : ℝ) := by positivity
    linarith
  -- Main Fourier regime `6 * Q ≤ N`.
  have h6Q : 6 * Q ≤ (N : ℝ) := le_of_not_gt hbig
  let Qnat : ℕ := Nat.floor Q
  have hQnat_le : (Qnat : ℝ) ≤ Q := Nat.floor_le (by positivity)
  let Hq : ℕ → ℕ := fun q => Nat.floor ((q : ℝ) * (N : ℝ) / (6 * Q))
  let L : ℕ := N / 6
  have h2L : 2 * L ≤ N := by unfold L; omega
  have hHq_ge1 : ∀ q ∈ Finset.Icc 1 Qnat, 1 ≤ Hq q := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (by positivity)]
    nlinarith
  have hHq_le_exact : ∀ q ∈ Finset.Icc 1 Qnat, (Hq q : ℝ) ≤ (q : ℝ) * (N : ℝ) / (6 * Q) := by
    intro q _
    exact Nat.floor_le (by positivity)
  have hHq_le_L : ∀ q ∈ Finset.Icc 1 Qnat, Hq q ≤ L := by
    intro q hq
    have hqQ : (q : ℝ) ≤ Q := (show (q : ℝ) ≤ Qnat by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hQnat_le
    have hle1 : (Hq q : ℝ) ≤ (N : ℝ) / 6 := by
      calc
        (Hq q : ℝ) ≤ (q : ℝ) * (N : ℝ) / (6 * Q) := hHq_le_exact q hq
        _ ≤ Q * (N : ℝ) / (6 * Q) := by gcongr
        _ = (N : ℝ) / 6 := by field_simp [show (Q : ℝ) ≠ 0 by linarith]
    have hle2 : 6 * (Hq q : ℝ) ≤ (N : ℝ) := by linarith
    have hle_nat : 6 * Hq q ≤ N := by exact_mod_cast hle2
    unfold L
    omega
  have hq_div_Hq : ∀ q ∈ Finset.Icc 1 Qnat, (q : ℝ) / (Hq q : ℝ) ≤ 12 * Q / (N : ℝ) := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hHqpos : (0 : ℝ) < Hq q := by exact_mod_cast hHq_ge1 q hq
    let x : ℝ := (q : ℝ) * (N : ℝ) / (6 * Q)
    have hx1 : 1 ≤ x := by
      unfold x
      rw [one_le_div (by positivity)]
      nlinarith
    have hfloor_half : x / 2 ≤ (Hq q : ℝ) := by
      change x / 2 ≤ (Nat.floor x : ℝ)
      by_cases hx2 : x < 2
      · have h1nat : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx1)
        have h1r : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1nat
        linarith
      · have hge2 : 2 ≤ x := le_of_not_gt hx2
        have hlt := Nat.sub_one_lt_floor x
        linarith
    rw [div_le_div_iff₀ hHqpos hNpos]
    have hx_def : x / 2 = (q : ℝ) * (N : ℝ) / (12 * Q) := by unfold x; ring
    rw [hx_def, div_le_iff₀ (by positivity : (0 : ℝ) < 12 * Q)] at hfloor_half
    linarith
  -- Pointwise lower bound `1/4 ≤ smoothArcKernel Qnat Hq θ` on `inHypArc M Q`.
  have hΨ_ge : ∀ θ : ℝ, inHypArc M Q θ → (1 / 4 : ℝ) ≤ smoothArcKernel Qnat Hq θ := by
    intro θ harc
    obtain ⟨q, hq1, hqQ, a, ha⟩ := harc
    have hq_mem : q ∈ Finset.Icc 1 Qnat :=
      Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqQ⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hHqpos : (0 : ℝ) < Hq q := by exact_mod_cast hHq_ge1 q hq_mem
    let r : ℕ := (a % (q : ℤ)).toNat
    have hr_lt : r < q := by
      have hmod_nonneg : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a (by omega)
      have hmod_lt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a (by omega)
      omega
    have hr_mem : r ∈ Finset.range q := Finset.mem_range.mpr hr_lt
    have hr_cast : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
    have hdiv_mod : (q : ℤ) * (a / (q : ℤ)) + (r : ℤ) = a := by
      rw [hr_cast]
      exact Int.mul_ediv_add_emod a (q : ℤ)
    have hshift : θ - (r : ℝ) / (q : ℝ) = (θ - (a : ℝ) / (q : ℝ)) + ((a / (q : ℤ) : ℤ) : ℝ) := by
      have hreal : (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) + (r : ℝ) = (a : ℝ) := by exact_mod_cast hdiv_mod
      field_simp [hqpos.ne']
      linarith
    have herr : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (6 * (Hq q : ℝ)) := by
      have h1 : (q : ℝ) * (N : ℝ) * |θ - (a : ℝ) / (q : ℝ)| ≤ Q := by
        rw [hNcast]
        nlinarith [abs_nonneg (θ - (a : ℝ) / (q : ℝ))]
      have h2 : |θ - (a : ℝ) / (q : ℝ)| ≤ Q / ((q : ℝ) * (N : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : Q / ((q : ℝ) * (N : ℝ)) ≤ 1 / (6 * (Hq q : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hHq_le := hHq_le_exact q hq_mem
        rw [le_div_iff₀ (by positivity)] at hHq_le
        linarith
      exact h2.trans h3
    have hterm : (1 / 4 : ℝ) ≤ fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2) := by
      rw [hshift, fejerSum_add_int]
      have hge := fejerSum_ge_near_zero (Hq q) (hHq_ge1 q hq_mem) (θ - (a : ℝ) / (q : ℝ)) herr
      rw [le_div_iff₀ (sq_pos_of_pos hHqpos)]
      linarith
    have hinner : fejerSum (Hq q) (θ - (r : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2) ≤
        ∑ r' ∈ Finset.range q, fejerSum (Hq q) (θ - (r' : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2) :=
      Finset.single_le_sum
        (f := fun r' : ℕ => fejerSum (Hq q) (θ - (r' : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2))
        (fun r' _ => div_nonneg (fejerSum_nonneg _ _) (sq_nonneg _)) hr_mem
    have houter : (∑ r' ∈ Finset.range q, fejerSum (Hq q) (θ - (r' : ℝ) / (q : ℝ)) / ((Hq q : ℝ) ^ 2)) ≤
        smoothArcKernel Qnat Hq θ :=
      Finset.single_le_sum
        (f := fun q' : ℕ => ∑ r' ∈ Finset.range q', fejerSum (Hq q') (θ - (r' : ℝ) / (q' : ℝ)) / ((Hq q' : ℝ) ^ 2))
        (fun q' _ => Finset.sum_nonneg fun r' _ => div_nonneg (fejerSum_nonneg _ _) (sq_nonneg _)) hq_mem
    exact hterm.trans (hinner.trans houter)
  -- Pointwise bounds on `smoothArcCoeff Qnat Hq 0` and `smoothArcCoeff Qnat Hq n` (`n ≠ 0`).
  have hc0 : smoothArcCoeff Qnat Hq 0 ≤ 12 * Q ^ 2 / (N : ℝ) := by
    unfold smoothArcCoeff
    calc
      ∑ q ∈ (Finset.Icc 1 Qnat).filter (fun q : ℕ => (q : ℤ) ∣ (0 : ℤ) ∧ |(0 : ℤ)| < (Hq q : ℤ)),
          (q : ℝ) * (((Hq q : ℤ) - |(0 : ℤ)| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2)
          ≤ ∑ _q ∈ Finset.Icc 1 Qnat, (12 * Q / (N : ℝ)) := by
            refine (Finset.sum_le_sum fun q hq => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            have hqI := (Finset.mem_filter.mp hq).1
            have hHqpos : (0 : ℝ) < Hq q := by exact_mod_cast hHq_ge1 q hqI
            have hsimp : (q : ℝ) * (((Hq q : ℤ) - |(0 : ℤ)| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) =
                (q : ℝ) / (Hq q : ℝ) := by
              simp only [abs_zero, sub_zero, Int.cast_natCast]
              field_simp [hHqpos.ne']
            rw [hsimp]
            exact hq_div_Hq q hqI
      _ = (Qnat : ℝ) * (12 * Q / (N : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : Qnat + 1 - 1 = Qnat := by omega
            rw [this]
      _ ≤ Q * (12 * Q / (N : ℝ)) := by gcongr
      _ = 12 * Q ^ 2 / (N : ℝ) := by ring
  have hcn : ∀ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
      smoothArcCoeff Qnat Hq n ≤ (maxDivisor N : ℝ) * (12 * Q / (N : ℝ)) := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hnI := Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2
    have hnat1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
    have hnatN : n.natAbs ≤ N := by
      have : n.natAbs ≤ L := by omega
      omega
    let F : Finset ℕ := (Finset.Icc 1 Qnat).filter (fun q : ℕ => (q : ℤ) ∣ n ∧ |n| < (Hq q : ℤ))
    have hF_sub : F ⊆ n.natAbs.divisors := by
      intro q hq
      obtain ⟨_, hdvd, _⟩ := Finset.mem_filter.mp hq
      have hnat_dvd : q ∣ n.natAbs := by
        obtain ⟨k, hk⟩ := hdvd
        exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
      exact Nat.mem_divisors.mpr ⟨hnat_dvd, Int.natAbs_ne_zero.mpr hn0⟩
    have hF_card : (F.card : ℝ) ≤ (maxDivisor N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hF_sub).trans (divisors_card_le_maxDivisor hnat1 hnatN)
    unfold smoothArcCoeff
    calc
      ∑ q ∈ F, (q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2)
          ≤ ∑ _q ∈ F, (12 * Q / (N : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqI := (Finset.mem_filter.mp hq).1
            have hHqpos : (0 : ℝ) < Hq q := by exact_mod_cast hHq_ge1 q hqI
            have hle1 : (q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2) ≤
                (q : ℝ) / (Hq q : ℝ) := by
              have hnum : (((Hq q : ℤ) - |n| : ℤ) : ℝ) ≤ (Hq q : ℝ) := by
                push_cast
                linarith [abs_nonneg (n : ℝ)]
              calc
                (q : ℝ) * (((Hq q : ℤ) - |n| : ℤ) : ℝ) / ((Hq q : ℝ) ^ 2)
                    ≤ (q : ℝ) * (Hq q : ℝ) / ((Hq q : ℝ) ^ 2) := by gcongr
                _ = (q : ℝ) / (Hq q : ℝ) := by field_simp [hHqpos.ne']
            exact hle1.trans (hq_div_Hq q hqI)
      _ = (F.card : ℝ) * (12 * Q / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxDivisor N : ℝ) * (12 * Q / (N : ℝ)) := by gcongr
  -- Assemble lower bound, Fourier identity, zero mode, and nonzero modes via `fejer_large_sieve`.
  have hedge_le : (1 / 4 : ℝ) * (hypArcEdges M Q R : ℝ) ≤
      ∑ α ∈ R, ∑ β ∈ R, smoothArcKernel Qnat Hq (α - β) := by
    have hboole : (hypArcEdges M Q R : ℝ) =
        ∑ α ∈ R, ∑ β ∈ R, if inHypArc M Q (α - β) then (1 : ℝ) else 0 := by
      unfold hypArcEdges
      rw [← Finset.sum_boole, Finset.sum_product]
    rw [hboole, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    split_ifs with h
    · simpa using hΨ_ge (α - β) h
    · simpa using smoothArcKernel_nonneg Qnat Hq (α - β)
  have hquad := smoothArcKernel_quad Qnat L Hq hHq_le_L R
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit0 : ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      smoothArcCoeff Qnat Hq n * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 =
      smoothArcCoeff Qnat Hq 0 * (R.card : ℝ) ^ 2 +
      ∑ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
        smoothArcCoeff Qnat Hq n * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    simp [e1_zero]
  have hnz_bd : ∑ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
      smoothArcCoeff Qnat Hq n * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 ≤
      96 * (maxDivisor N : ℝ) * Q * (R.card : ℝ) := by
    have hsieve := fejer_large_sieve N L hN h2L R hI (by simpa only [hNcast] using hsep)
    calc
      ∑ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
          smoothArcCoeff Qnat Hq n * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2
          ≤ ∑ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
              ((maxDivisor N : ℝ) * (12 * Q / (N : ℝ))) * ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hcn n hn) (sq_nonneg _)
      _ = ((maxDivisor N : ℝ) * (12 * Q / (N : ℝ))) *
            ∑ n ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0, ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((maxDivisor N : ℝ) * (12 * Q / (N : ℝ))) *
            ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖∑ α ∈ R, e1 ((n : ℝ) * α)‖ ^ 2 := by
            gcongr
            exact Finset.erase_subset _ _
      _ ≤ ((maxDivisor N : ℝ) * (12 * Q / (N : ℝ))) * (8 * (N : ℝ) * (R.card : ℝ)) := by gcongr
      _ = 96 * (maxDivisor N : ℝ) * Q * (R.card : ℝ) := by field_simp [hNpos.ne']; ring
  have hzero_bd : smoothArcCoeff Qnat Hq 0 * (R.card : ℝ) ^ 2 ≤
      12 * (Q ^ 2 / (N : ℝ)) * (R.card : ℝ) ^ 2 := by
    calc
      smoothArcCoeff Qnat Hq 0 * (R.card : ℝ) ^ 2
          ≤ (12 * Q ^ 2 / (N : ℝ)) * (R.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hc0 (sq_nonneg _)
      _ = 12 * (Q ^ 2 / (N : ℝ)) * (R.card : ℝ) ^ 2 := by ring
  linarith

/-- `M^ε` asymptotic version of `hyperbolic_major_arc_edge_bound`. -/
theorem hyperbolic_major_arc_edge_bound_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ Q : ℝ, 1 ≤ Q → ∀ R : Finset ℝ,
      (∀ α ∈ R, 0 ≤ α ∧ α < 1) →
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) →
      (hypArcEdges M Q R : ℝ) ≤
        C * (M : ℝ) ^ ε * (Q * (R.card : ℝ) + Q ^ 2 / (M : ℝ) ^ 3 * (R.card : ℝ) ^ 2) := by
  obtain ⟨D, hD, H⟩ := uniform_maxDivisor ε hε
  refine ⟨384 * D + 48, by positivity, fun M hM Q hQ R hI hsep => ?_⟩
  have hedge := hyperbolic_major_arc_edge_bound M hM Q hQ R hI hsep
  have htau := H M hM
  have hMe : (1 : ℝ) ≤ (M : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hM) hε.le
  have h1 : 48 * (Q ^ 2 / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2 ≤
      (384 * D + 48) * (M : ℝ) ^ ε * (Q ^ 2 / (M : ℝ) ^ 3 * (R.card : ℝ) ^ 2) := by
    have hC : (48 : ℝ) ≤ (384 * D + 48) * (M : ℝ) ^ ε := by nlinarith
    have hnn : 0 ≤ Q ^ 2 / (M : ℝ) ^ 3 * (R.card : ℝ) ^ 2 := by positivity
    nlinarith
  have h2 : 384 * (maxDivisor (M ^ 3) : ℝ) * Q * (R.card : ℝ) ≤
      (384 * D + 48) * (M : ℝ) ^ ε * (Q * (R.card : ℝ)) := by
    have hC : 384 * (maxDivisor (M ^ 3) : ℝ) ≤ (384 * D + 48) * (M : ℝ) ^ ε := by nlinarith
    have hnn : 0 ≤ Q * (R.card : ℝ) := by positivity
    nlinarith
  linarith

/-!
## Part 6: Weighted hyperbolic major-arc kernel (Bourgain critical `p = 3` kernel)
-/

open scoped Classical in
/-- Hyperbolic major-arc weight at exponent `γ`:
`sup { (q (1 + M^3 |θ - a/q|))^{-γ} : 1 ≤ q ≤ Qmax, a ∈ ℤ, q (1 + M^3 |θ - a/q|) ≤ Qmax }`
(taking `0` outside the major arcs). -/
noncomputable def hypArcWeight (M : ℕ) (Qmax γ : ℝ) (θ : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {w : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Qmax ∧ ∃ a : ℤ,
    (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) ≤ Qmax ∧
    w = ((q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|)) ^ (-γ)})

private theorem hypArcWeight_bddAbove (M : ℕ) (Qmax γ θ : ℝ) (hγ : 0 ≤ γ) :
    BddAbove (insert (0 : ℝ) {w : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Qmax ∧ ∃ a : ℤ,
      (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) ≤ Qmax ∧
      w = ((q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|)) ^ (-γ)}) := by
  refine ⟨1, fun w hw => ?_⟩
  rcases hw with rfl | ⟨q, hq1, _, a, _, rfl⟩
  · norm_num
  · have hge1 : (1 : ℝ) ≤ (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) := by
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| by positivity]
    exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr hγ)

theorem hypArcWeight_nonneg (M : ℕ) (Qmax γ θ : ℝ) (hγ : 0 ≤ γ) :
    0 ≤ hypArcWeight M Qmax γ θ :=
  le_csSup (hypArcWeight_bddAbove M Qmax γ θ hγ) (Set.mem_insert 0 _)

theorem le_hypArcWeight (M : ℕ) (Qmax γ θ : ℝ) (hγ : 0 ≤ γ)
    (q : ℕ) (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax) (a : ℤ)
    (hval : (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) ≤ Qmax) :
    ((q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|)) ^ (-γ) ≤ hypArcWeight M Qmax γ θ :=
  le_csSup (hypArcWeight_bddAbove M Qmax γ θ hγ)
    (Set.mem_insert_of_mem 0 ⟨q, hq1, hqQ, a, hval, rfl⟩)

open scoped Classical in
private theorem hypArcWeight_le_dyadic_sum (M : ℕ) (Qmax γ θ : ℝ) (hγ : 0 ≤ γ) :
    hypArcWeight M Qmax γ θ ≤
      ∑ k ∈ Finset.range (Nat.log 2 (Nat.floor Qmax) + 1),
        ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) θ then (1 : ℝ) else 0) := by
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  intro w hw
  rcases hw with rfl | ⟨q, hq1, hqQ, a, hval, rfl⟩
  · exact Finset.sum_nonneg fun k _ => by
      split_ifs <;> positivity
  · let val : ℝ := (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|)
    have hval1 : 1 ≤ val := by
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      unfold val
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| by positivity]
    have hfv1 : 1 ≤ Nat.floor val := Nat.le_floor (by simpa using hval1)
    let k : ℕ := Nat.log 2 (Nat.floor val)
    have hfv_le : Nat.floor val ≤ Nat.floor Qmax := Nat.floor_mono hval
    have hk_le : k ≤ Nat.log 2 (Nat.floor Qmax) := Nat.log_mono_right hfv_le
    have hk_mem : k ∈ Finset.range (Nat.log 2 (Nat.floor Qmax) + 1) :=
      Finset.mem_range.mpr (by omega)
    have h2k_le : (2 : ℝ) ^ k ≤ val := by
      have hnat : 2 ^ k ≤ Nat.floor val := Nat.pow_log_le_self 2 (by omega)
      exact (show (2 : ℝ) ^ k ≤ (Nat.floor val : ℝ) by exact_mod_cast hnat).trans
        (Nat.floor_le (by linarith))
    have hval_lt : val < (2 : ℝ) ^ (k + 1) := by
      have hnat : Nat.floor val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hnat' : Nat.floor val + 1 ≤ 2 ^ (k + 1) := hnat
      have hreal : (Nat.floor val : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat'
      exact (Nat.lt_floor_add_one val).trans_le hreal
    have harc : inHypArc M ((2 : ℝ) ^ (k + 1)) θ := by
      refine ⟨q, hq1, ?_, a, hval_lt.le⟩
      have hq_le_val : (q : ℝ) ≤ val := by
        unfold val
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| by positivity]
      exact hq_le_val.trans hval_lt.le
    have hw_le : val ^ (-γ) ≤ ((2 : ℝ) ^ k) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2k_le (neg_nonpos.mpr hγ)
    have hsingle : ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) θ then (1 : ℝ) else 0) ≤
        ∑ j ∈ Finset.range (Nat.log 2 (Nat.floor Qmax) + 1),
          ((2 : ℝ) ^ j) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (j + 1)) θ then (1 : ℝ) else 0) :=
      Finset.single_le_sum
        (f := fun j => ((2 : ℝ) ^ j) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (j + 1)) θ then (1 : ℝ) else 0))
        (fun j _ => by split_ifs <;> positivity) hk_mem
    have h1 : val ^ (-γ) ≤ ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) θ then (1 : ℝ) else 0) := by
      simp [harc, hw_le]
    exact h1.trans hsingle

private theorem geom_sum_range_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq h1.ne]
  have hpos : 0 < 1 - ρ := sub_pos.mpr h1
  have hneg : (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) := by
    have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1.ne
    have hne2 : 1 - ρ ≠ 0 := hpos.ne'
    field_simp [hne1, hne2]
    ring
  rw [hneg]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) hpos.le

private theorem sum_pow_two_rpow_le (S : Finset ℕ) (U α : ℝ) (hU : 0 < U) (hα : 0 < α)
    (hle : ∀ k ∈ S, (2 : ℝ) ^ k ≤ U) :
    ∑ k ∈ S, ((2 : ℝ) ^ k) ^ α ≤ U ^ α / (1 - (2 : ℝ) ^ (-α)) := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hρ1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  by_cases hne : S.Nonempty
  · let kmax := S.max' hne
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hne
    have hkmax_le : ((2 : ℝ) ^ kmax) ^ α ≤ U ^ α :=
      Real.rpow_le_rpow (by positivity) (hle kmax hkmax_mem) hα.le
    have hfac : ∀ k ∈ S, ((2 : ℝ) ^ k) ^ α = ((2 : ℝ) ^ kmax) ^ α * ((2 : ℝ) ^ (-α)) ^ (kmax - k) := by
      intro k hk
      have hk_le : k ≤ kmax := Finset.le_max' S k hk
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1
      have hcast : ((kmax - k : ℕ) : ℝ) = (kmax : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      rw [hcast]
      ring
    have hsum_eq : ∑ k ∈ S, ((2 : ℝ) ^ k) ^ α =
        ((2 : ℝ) ^ kmax) ^ α * ∑ k ∈ S, ((2 : ℝ) ^ (-α)) ^ (kmax - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfac
    have hgeom : ∑ k ∈ S, ((2 : ℝ) ^ (-α)) ^ (kmax - k) ≤ 1 / (1 - (2 : ℝ) ^ (-α)) := by
      have hinj : Set.InjOn (fun k : ℕ => kmax - k) ↑S := by
        intro a ha b hb he
        dsimp only at he
        have ha' : a ≤ kmax := Finset.le_max' S a ha
        have hb' : b ≤ kmax := Finset.le_max' S b hb
        omega
      rw [← Finset.sum_image (f := fun j : ℕ => ((2 : ℝ) ^ (-α)) ^ j) hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans
        (geom_sum_range_le hρ0 hρ1 (kmax + 1))
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (by omega)
    rw [hsum_eq]
    calc
      ((2 : ℝ) ^ kmax) ^ α * ∑ k ∈ S, ((2 : ℝ) ^ (-α)) ^ (kmax - k)
          ≤ U ^ α * (1 / (1 - (2 : ℝ) ^ (-α))) :=
            mul_le_mul hkmax_le hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = U ^ α / (1 - (2 : ℝ) ^ (-α)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (by positivity) (sub_pos.mpr hρ1).le

private theorem sum_pow_two_neg_rpow_le (S : Finset ℕ) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ)
    (hgt : ∀ k ∈ S, r < (2 : ℝ) ^ k) :
    ∑ k ∈ S, ((2 : ℝ) ^ k) ^ (-γ) ≤ r ^ (-γ) / (1 - (2 : ℝ) ^ (-γ)) := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
  have hρ1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ)
  by_cases hne : S.Nonempty
  · let kmin := S.min' hne
    let kmax := S.max' hne
    have hkmin_mem : kmin ∈ S := Finset.min'_mem S hne
    have hkmin_le : ((2 : ℝ) ^ kmin) ^ (-γ) ≤ r ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hr (hgt kmin hkmin_mem).le (neg_nonpos.mpr hγ.le)
    have hfac : ∀ k ∈ S, ((2 : ℝ) ^ k) ^ (-γ) = ((2 : ℝ) ^ kmin) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ (k - kmin) := by
      intro k hk
      have hk_ge : kmin ≤ k := Finset.min'_le S k hk
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1
      have hcast : ((k - kmin : ℕ) : ℝ) = (k : ℝ) - (kmin : ℝ) := Nat.cast_sub hk_ge
      rw [hcast]
      ring
    have hsum_eq : ∑ k ∈ S, ((2 : ℝ) ^ k) ^ (-γ) =
        ((2 : ℝ) ^ kmin) ^ (-γ) * ∑ k ∈ S, ((2 : ℝ) ^ (-γ)) ^ (k - kmin) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfac
    have hgeom : ∑ k ∈ S, ((2 : ℝ) ^ (-γ)) ^ (k - kmin) ≤ 1 / (1 - (2 : ℝ) ^ (-γ)) := by
      have hinj : Set.InjOn (fun k : ℕ => k - kmin) ↑S := by
        intro a ha b hb he
        dsimp only at he
        have ha' : kmin ≤ a := Finset.min'_le S a ha
        have hb' : kmin ≤ b := Finset.min'_le S b hb
        omega
      rw [← Finset.sum_image (f := fun j : ℕ => ((2 : ℝ) ^ (-γ)) ^ j) hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans
        (geom_sum_range_le hρ0 hρ1 (kmax + 1))
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hk_le : k ≤ kmax := Finset.le_max' S k hk
      exact Finset.mem_range.mpr (by omega)
    rw [hsum_eq]
    calc
      ((2 : ℝ) ^ kmin) ^ (-γ) * ∑ k ∈ S, ((2 : ℝ) ^ (-γ)) ^ (k - kmin)
          ≤ r ^ (-γ) * (1 / (1 - (2 : ℝ) ^ (-γ))) :=
            mul_le_mul hkmin_le hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = r ^ (-γ) / (1 - (2 : ℝ) ^ (-γ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (by positivity) (sub_pos.mpr hρ1).le

/-- General weighted hyperbolic major-arc kernel bound for any exponent `γ ∈ (0, 1)`. -/
theorem weighted_major_arc_kernel_general (M : ℕ) (hM : 1 ≤ M) (Qmax γ : ℝ)
    (hQ : 1 ≤ Qmax) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (R : Finset ℝ)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) :
    ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax γ (α - β) ≤
      (1 / (1 - (2 : ℝ) ^ (-γ)) + 768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) *
        (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (2 - γ) +
      384 * ((min (R.card : ℝ) Qmax) ^ (2 - γ) / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2 := by
  classical
  by_cases hRempty : R = ∅
  · subst hRempty
    have h2γ : (2 - γ : ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow h2γ]
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hRempty)
  let r : ℝ := R.card
  let τ : ℝ := maxDivisor (M ^ 3)
  have hτ1 : (1 : ℝ) ≤ τ := by
    unfold τ
    exact_mod_cast one_le_maxDivisor (Nat.one_le_pow 3 M hM)
  let K : ℕ := Nat.log 2 (Nat.floor Qmax) + 1
  -- Step 1: Dyadic cover of `hypArcWeight`.
  have hdyad : ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax γ (α - β) ≤
      ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) := by
    calc
      ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax γ (α - β)
          ≤ ∑ α ∈ R, ∑ β ∈ R, ∑ k ∈ Finset.range K,
              ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) (α - β) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
              hypArcWeight_le_dyadic_sum M Qmax γ (α - β) hγ0.le
      _ = ∑ α ∈ R, ∑ k ∈ Finset.range K, ∑ β ∈ R,
              ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) (α - β) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ α ∈ R, ∑ β ∈ R,
              ((2 : ℝ) ^ k) ^ (-γ) * (if inHypArc M ((2 : ℝ) ^ (k + 1)) (α - β) then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hboole : (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) =
                ∑ α ∈ R, ∑ β ∈ R, if inHypArc M ((2 : ℝ) ^ (k + 1)) (α - β) then (1 : ℝ) else 0 := by
              unfold hypArcEdges
              rw [← Finset.sum_boole, Finset.sum_product]
            rw [hboole, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
  -- Step 2: Split `range K` into `Slow` (`2^k ≤ r`) and `Shigh` (`r < 2^k`).
  let Slow := (Finset.range K).filter fun k => (2 : ℝ) ^ k ≤ r
  let Shigh := (Finset.range K).filter fun k => r < (2 : ℝ) ^ k
  have hdisj : Disjoint Slow Shigh := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hunion : Slow ∪ Shigh = Finset.range K := by
    ext k
    simp only [Slow, Shigh, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : (2 : ℝ) ^ k ≤ r
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  -- Part A: High scales (`2^k > r`), using trivial edge count `≤ r^2`.
  have hhigh : ∑ k ∈ Shigh, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) ≤
      (1 / (1 - (2 : ℝ) ^ (-γ))) * r ^ (2 - γ) := by
    have htriv : ∀ k : ℕ, (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) ≤ r ^ 2 := fun k => by
      have hc : hypArcEdges M ((2 : ℝ) ^ (k + 1)) R ≤ (R ×ˢ R).card := Finset.card_filter_le _ _
      rw [Finset.card_product, ← sq] at hc
      unfold r
      exact_mod_cast hc
    calc
      ∑ k ∈ Shigh, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ)
          ≤ ∑ k ∈ Shigh, ((2 : ℝ) ^ k) ^ (-γ) * r ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htriv k) (by positivity)
      _ = (∑ k ∈ Shigh, ((2 : ℝ) ^ k) ^ (-γ)) * r ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (r ^ (-γ) / (1 - (2 : ℝ) ^ (-γ))) * r ^ 2 := by
            gcongr
            exact sum_pow_two_neg_rpow_le Shigh r γ hRpos hγ0 fun k hk => (Finset.mem_filter.mp hk).2
      _ = (1 / (1 - (2 : ℝ) ^ (-γ))) * r ^ (2 - γ) := by
            have hrpow : r ^ (-γ) * r ^ 2 = r ^ (2 - γ) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_add hRpos]
              congr 1; norm_num; ring
            calc
              (r ^ (-γ) / (1 - (2 : ℝ) ^ (-γ))) * r ^ 2
                  = (1 / (1 - (2 : ℝ) ^ (-γ))) * (r ^ (-γ) * r ^ 2) := by ring
              _ = (1 / (1 - (2 : ℝ) ^ (-γ))) * r ^ (2 - γ) := by rw [hrpow]
  -- Part B: Low scales (`2^k ≤ min r Qmax`), using `hyperbolic_major_arc_edge_bound`.
  let U : ℝ := min r Qmax
  have hUpos : 0 < U := lt_min hRpos (by linarith)
  have hSlow_le : ∀ k ∈ Slow, (2 : ℝ) ^ k ≤ U := by
    intro k hk
    obtain ⟨hkK, hkr⟩ := Finset.mem_filter.mp hk
    refine le_min hkr ?_
    have hkl : k ≤ Nat.log 2 (Nat.floor Qmax) := by
      unfold K at hkK
      rw [Finset.mem_range] at hkK
      omega
    have hfl1 : 1 ≤ Nat.floor Qmax := Nat.le_floor (by simpa using hQ)
    have hnat : 2 ^ k ≤ Nat.floor Qmax :=
      (Nat.pow_le_pow_right (by decide) hkl).trans (Nat.pow_log_le_self 2 (by omega))
    exact (show (2 : ℝ) ^ k ≤ (Nat.floor Qmax : ℝ) by exact_mod_cast hnat).trans
      (Nat.floor_le (by linarith))
  have hlow : ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) ≤
      (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) +
      384 * (U ^ (2 - γ) / (M : ℝ) ^ 3) * r ^ 2 := by
    have hterm : ∀ k ∈ Slow,
        ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) ≤
          (192 * r ^ 2 / (M : ℝ) ^ 3) * ((2 : ℝ) ^ k) ^ (2 - γ) +
          (768 * τ * r) * ((2 : ℝ) ^ k) ^ (1 - γ) := by
      intro k _
      have hQ2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hedge := hyperbolic_major_arc_edge_bound M hM ((2 : ℝ) ^ (k + 1)) hQ2 R hI hsep
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hp1 : ((2 : ℝ) ^ k) ^ (-γ) * ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ (2 - γ) := by
        rw [pow_succ (2 : ℝ) k, mul_pow]
        have heq : ((2 : ℝ) ^ k) ^ (-γ) * ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k) ^ (2 - γ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_add h2k_pos]
          congr 1; norm_num; ring
        linarith
      have hp2 : ((2 : ℝ) ^ k) ^ (-γ) * (2 : ℝ) ^ (k + 1) = 2 * ((2 : ℝ) ^ k) ^ (1 - γ) := by
        rw [pow_succ (2 : ℝ) k]
        have heq : ((2 : ℝ) ^ k) ^ (-γ) * (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ (1 - γ) := by
          conv_lhs => rhs; rw [← Real.rpow_one ((2 : ℝ) ^ k)]
          rw [← Real.rpow_add h2k_pos]
          congr 1; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hedge (by positivity : 0 ≤ ((2 : ℝ) ^ k) ^ (-γ))
      change ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ) ≤
        ((2 : ℝ) ^ k) ^ (-γ) * (48 * (((2 : ℝ) ^ (k + 1)) ^ 2 / (M : ℝ) ^ 3) * r ^ 2 +
          384 * τ * (2 : ℝ) ^ (k + 1) * r) at hmul
      refine hmul.trans_eq ?_
      have hA : ((2 : ℝ) ^ k) ^ (-γ) * (48 * (((2 : ℝ) ^ (k + 1)) ^ 2 / (M : ℝ) ^ 3) * r ^ 2) =
          (192 * r ^ 2 / (M : ℝ) ^ 3) * ((2 : ℝ) ^ k) ^ (2 - γ) := by
        calc
          ((2 : ℝ) ^ k) ^ (-γ) * (48 * (((2 : ℝ) ^ (k + 1)) ^ 2 / (M : ℝ) ^ 3) * r ^ 2)
              = (48 * r ^ 2 / (M : ℝ) ^ 3) * (((2 : ℝ) ^ k) ^ (-γ) * ((2 : ℝ) ^ (k + 1)) ^ 2) := by ring
          _ = (48 * r ^ 2 / (M : ℝ) ^ 3) * (4 * ((2 : ℝ) ^ k) ^ (2 - γ)) := by rw [hp1]
          _ = (192 * r ^ 2 / (M : ℝ) ^ 3) * ((2 : ℝ) ^ k) ^ (2 - γ) := by ring
      have hB : ((2 : ℝ) ^ k) ^ (-γ) * (384 * τ * (2 : ℝ) ^ (k + 1) * r) =
          (768 * τ * r) * ((2 : ℝ) ^ k) ^ (1 - γ) := by
        calc
          ((2 : ℝ) ^ k) ^ (-γ) * (384 * τ * (2 : ℝ) ^ (k + 1) * r)
              = (384 * τ * r) * (((2 : ℝ) ^ k) ^ (-γ) * (2 : ℝ) ^ (k + 1)) := by ring
          _ = (384 * τ * r) * (2 * ((2 : ℝ) ^ k) ^ (1 - γ)) := by rw [hp2]
          _ = (768 * τ * r) * ((2 : ℝ) ^ k) ^ (1 - γ) := by ring
      rw [mul_add, hA, hB]
    have hsum1 := sum_pow_two_rpow_le Slow U (2 - γ) hUpos (by linarith) hSlow_le
    have hsum2 := sum_pow_two_rpow_le Slow U (1 - γ) hUpos (by linarith) hSlow_le
    have hden1 : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 - γ)) := by
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 - γ) := by
        conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hinv : (2 : ℝ) ^ (-(2 - γ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (by norm_num) h2le
      linarith
    have hsum1' : ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (2 - γ) ≤ 2 * U ^ (2 - γ) := by
      refine hsum1.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ U ^ (2 - γ) by positivity]
    have hUr : U ^ (1 - γ) ≤ r ^ (1 - γ) :=
      Real.rpow_le_rpow hUpos.le (min_le_left r Qmax) (by linarith)
    have hrpow1 : r * r ^ (1 - γ) = r ^ (2 - γ) := by
      conv_lhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hRpos]
      congr 1; ring
    have hpos_den2 : 0 < 1 - (2 : ℝ) ^ (-(1 - γ)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hpart1 : (192 * r ^ 2 / (M : ℝ) ^ 3) * ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (2 - γ) ≤
        384 * (U ^ (2 - γ) / (M : ℝ) ^ 3) * r ^ 2 := by
      calc
        (192 * r ^ 2 / (M : ℝ) ^ 3) * ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (2 - γ)
            ≤ (192 * r ^ 2 / (M : ℝ) ^ 3) * (2 * U ^ (2 - γ)) := by gcongr
        _ = 384 * (U ^ (2 - γ) / (M : ℝ) ^ 3) * r ^ 2 := by ring
    have hpart2 : (768 * τ * r) * ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (1 - γ) ≤
        (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) := by
      calc
        (768 * τ * r) * ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (1 - γ)
            ≤ (768 * τ * r) * (U ^ (1 - γ) / (1 - (2 : ℝ) ^ (-(1 - γ)))) := by gcongr
        _ ≤ (768 * τ * r) * (r ^ (1 - γ) / (1 - (2 : ℝ) ^ (-(1 - γ)))) := by gcongr
        _ = (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * (r * r ^ (1 - γ)) := by ring
        _ = (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) := by rw [hrpow1]
    calc
      ∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (-γ) * (hypArcEdges M ((2 : ℝ) ^ (k + 1)) R : ℝ)
          ≤ ∑ k ∈ Slow, ((192 * r ^ 2 / (M : ℝ) ^ 3) * ((2 : ℝ) ^ k) ^ (2 - γ) +
              (768 * τ * r) * ((2 : ℝ) ^ k) ^ (1 - γ)) := Finset.sum_le_sum hterm
      _ = (192 * r ^ 2 / (M : ℝ) ^ 3) * (∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (2 - γ)) +
          (768 * τ * r) * (∑ k ∈ Slow, ((2 : ℝ) ^ k) ^ (1 - γ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 384 * (U ^ (2 - γ) / (M : ℝ) ^ 3) * r ^ 2 +
          (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) := add_le_add hpart1 hpart2
      _ = (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) +
          384 * (U ^ (2 - γ) / (M : ℝ) ^ 3) * r ^ 2 := by ring
  -- Combine Part A and Part B.
  rw [← hunion, Finset.sum_union hdisj] at hdyad
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ0))
  have hhigh_tau : (1 / (1 - (2 : ℝ) ^ (-γ))) * r ^ (2 - γ) ≤
      (1 / (1 - (2 : ℝ) ^ (-γ))) * τ * r ^ (2 - γ) := by
    have hnn : 0 ≤ (1 / (1 - (2 : ℝ) ^ (-γ))) * r ^ (2 - γ) := by positivity
    nlinarith
  have hcomb : (1 / (1 - (2 : ℝ) ^ (-γ))) * τ * r ^ (2 - γ) +
      (768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) =
      (1 / (1 - (2 : ℝ) ^ (-γ)) + 768 / (1 - (2 : ℝ) ^ (-(1 - γ)))) * τ * r ^ (2 - γ) := by ring
  linarith

private theorem cubic_geom_const_le :
    1 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) + 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ)))) ≤ 2310 := by
  have h1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
    have h3 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    by_contra hlt
    have hgt : (4 / 5 : ℝ) < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (by decide : 3 ≠ 0)
    linarith
  have h2 : (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ))) ≤ 2 / 3 := by
    have h3 : ((2 : ℝ) ^ (-(1 - (1 / 3 : ℝ)))) ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    by_contra hlt
    have hgt : (2 / 3 : ℝ) < (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ))) := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (by decide : 3 ≠ 0)
    linarith
  have hinv1 : 1 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv2 : 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ)))) ≤ 2304 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- Bourgain critical `p = 3` (`γ = 1/3`) weighted hyperbolic major-arc kernel bound
for arbitrary `1/M^3`-separated `R ⊆ [0, 1)` and `1 ≤ Qmax ≤ M^(3/2)`. -/
theorem weighted_major_arc_kernel_cubic (M : ℕ) (hM : 1 ≤ M) (Qmax : ℝ)
    (hQ1 : 1 ≤ Qmax) (hQmax : Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ))
    (R : Finset ℝ)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) :
    ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax (1 / 3) (α - β) ≤
      2310 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) +
      384 * Qmax ^ (-(1 / 3 : ℝ)) * (R.card : ℝ) ^ 2 := by
  have hgen := weighted_major_arc_kernel_general M hM Qmax (1 / 3) hQ1 (by norm_num) (by norm_num) R hI hsep
  have h53 : (2 : ℝ) - 1 / 3 = 5 / 3 := by norm_num
  rw [h53] at hgen
  have h1 : (1 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) + 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ))))) *
      (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) ≤
      2310 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by
    have hnn : 0 ≤ (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by positivity
    nlinarith [cubic_geom_const_le]
  have h2 : (min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) / (M : ℝ) ^ 3 ≤ Qmax ^ (-(1 / 3 : ℝ)) := by
    have hmin_nn : 0 ≤ min (R.card : ℝ) Qmax := le_min (Nat.cast_nonneg _) (by linarith)
    have hmin_le : (min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) ≤ Qmax ^ (5 / 3 : ℝ) :=
      Real.rpow_le_rpow hmin_nn (min_le_right _ _) (by norm_num)
    have hQ2 : Qmax ^ 2 ≤ (M : ℝ) ^ 3 := by
      have hsq := pow_le_pow_left₀ (by linarith) hQmax 2
      have hM3 : ((M : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (M : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
      rwa [hM3] at hsq
    have hQpos : 0 < Qmax := by linarith
    have hM3pos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
    have hsplit : Qmax ^ (5 / 3 : ℝ) = Qmax ^ 2 * Qmax ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast Qmax 2, ← Real.rpow_add hQpos]
      congr 1; norm_num
    rw [div_le_iff₀ hM3pos]
    calc
      (min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) ≤ Qmax ^ (5 / 3 : ℝ) := hmin_le
      _ = Qmax ^ 2 * Qmax ^ (-(1 / 3 : ℝ)) := hsplit
      _ ≤ (M : ℝ) ^ 3 * Qmax ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
      _ = Qmax ^ (-(1 / 3 : ℝ)) * (M : ℝ) ^ 3 := mul_comm _ _
  have h3 : 384 * ((min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2 ≤
      384 * Qmax ^ (-(1 / 3 : ℝ)) * (R.card : ℝ) ^ 2 := by
    have hnn : 0 ≤ 384 * (R.card : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

/-- Pure `|R|^(5/3)` Bourgain bound when `|R| ≤ M^(3/2)` (valid for any `Qmax ≥ 1`). -/
theorem weighted_major_arc_kernel_cubic_small_set (M : ℕ) (hM : 1 ≤ M) (Qmax : ℝ) (hQ1 : 1 ≤ Qmax)
    (R : Finset ℝ) (hRsmall : (R.card : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ))
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) :
    ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax (1 / 3) (α - β) ≤
      2694 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by
  have hgen := weighted_major_arc_kernel_general M hM Qmax (1 / 3) hQ1 (by norm_num) (by norm_num) R hI hsep
  have h53 : (2 : ℝ) - 1 / 3 = 5 / 3 := by norm_num
  rw [h53] at hgen
  have h1 : (1 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) + 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 3 : ℝ))))) *
      (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) ≤
      2310 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by
    have hnn : 0 ≤ (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by positivity
    nlinarith [cubic_geom_const_le]
  have hR2 : (R.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hRsmall 2
    have hM3 : ((M : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (M : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rwa [hM3] at hsq
  have hM3pos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
  have hmin_le : (min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) ≤ (R.card : ℝ) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (le_min (Nat.cast_nonneg _) (by linarith)) (min_le_left _ _) (by norm_num)
  have hτ1 : (1 : ℝ) ≤ (maxDivisor (M ^ 3) : ℝ) := by
    exact_mod_cast one_le_maxDivisor (Nat.one_le_pow 3 M hM)
  have h2 : 384 * ((min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2 ≤
      384 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by
    calc
      384 * ((min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) / (M : ℝ) ^ 3) * (R.card : ℝ) ^ 2
          = 384 * (min (R.card : ℝ) Qmax) ^ (5 / 3 : ℝ) * ((R.card : ℝ) ^ 2 / (M : ℝ) ^ 3) := by ring
      _ ≤ 384 * (R.card : ℝ) ^ (5 / 3 : ℝ) * 1 := by
            have hfrac : (R.card : ℝ) ^ 2 / (M : ℝ) ^ 3 ≤ 1 := (div_le_one hM3pos).mpr hR2
            exact mul_le_mul (by gcongr) hfrac (by positivity) (by positivity)
      _ = 384 * 1 * (R.card : ℝ) ^ (5 / 3 : ℝ) := by ring
      _ ≤ 384 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) := by gcongr
  linarith

/-- `M^ε` asymptotic form of the Bourgain critical `p = 3` weighted major-arc kernel bound. -/
theorem weighted_major_arc_kernel_cubic_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ Qmax : ℝ,
      1 ≤ Qmax → Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ) → ∀ R : Finset ℝ,
      (∀ α ∈ R, 0 ≤ α ∧ α < 1) →
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) →
      ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax (1 / 3) (α - β) ≤
        C * (M : ℝ) ^ ε * (R.card : ℝ) ^ (5 / 3 : ℝ) +
        384 * Qmax ^ (-(1 / 3 : ℝ)) * (R.card : ℝ) ^ 2 := by
  obtain ⟨D, hD, H⟩ := uniform_maxDivisor ε hε
  refine ⟨2310 * D, by positivity, fun M hM Qmax hQ1 hQmax R hI hsep => ?_⟩
  have hbase := weighted_major_arc_kernel_cubic M hM Qmax hQ1 hQmax R hI hsep
  have htau := H M hM
  have h1 : 2310 * (maxDivisor (M ^ 3) : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) ≤
      2310 * D * (M : ℝ) ^ ε * (R.card : ℝ) ^ (5 / 3 : ℝ) := by
    have hnn : 0 ≤ (R.card : ℝ) ^ (5 / 3 : ℝ) := by positivity
    nlinarith
  linarith

/-!
## Part 7: Bourgain critical `L⁶` large-values bound from `tt_star_bound` + major-arc kernel
-/

/-- Coupling `tt_star_bound` with `weighted_major_arc_kernel_cubic`:
if the complete cubic Weyl sum admits a pointwise major/minor-arc bound at scale `Qmax ≤ M^(3/2)`
and `lam` exceeds the minor-arc threshold, then the separated large-values set satisfies
`|R| * lam^6 ≤ (4620 * B * maxDivisor(M^3))^3 * Z^3 * M^3`. -/
theorem tt_star_bourgain_large_values (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (Qmax B : ℝ) (hQ1 : 1 ≤ Qmax) (hQmax : Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ)) (hB : 0 ≤ B)
    (hweyl : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤
      B * (M : ℝ) * (hypArcWeight M Qmax (1 / 3) θ + Qmax ^ (-(1 / 3 : ℝ))))
    (R : Finset ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hI : ∀ α ∈ R, 0 ≤ α ∧ α < 1)
    (hsep : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|)
    (hlarge : ∀ α ∈ R, lam ≤ ‖∑ n ∈ A, phaseExp (evalPhase P) α n‖)
    (hthr : 770 * B * (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)) ≤ lam ^ 2) :
    (R.card : ℝ) * lam ^ 6 ≤
      (4620 * B * (maxDivisor (M ^ 3) : ℝ)) ^ 3 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
  by_cases hRempty : R = ∅
  · subst hRempty
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hRempty)
  let r : ℝ := R.card
  let Z : ℝ := A.card
  let τ : ℝ := maxDivisor (M ^ 3)
  have htt := tt_star_bound P M A hA R lam hlam hlarge
  have hkern := weighted_major_arc_kernel_cubic M hM Qmax hQ1 hQmax R hI hsep
  have hsum_weyl : ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) (α - β) n‖ ≤
      B * (M : ℝ) * (2310 * τ * r ^ (5 / 3 : ℝ) + 385 * Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2) := by
    calc
      ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) (α - β) n‖
          ≤ ∑ α ∈ R, ∑ β ∈ R,
              (B * (M : ℝ) * (hypArcWeight M Qmax (1 / 3) (α - β) + Qmax ^ (-(1 / 3 : ℝ)))) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hweyl (α - β)
      _ = B * (M : ℝ) * ((∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax (1 / 3) (α - β)) +
            Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            unfold r
            ring
      _ ≤ B * (M : ℝ) * ((2310 * τ * r ^ (5 / 3 : ℝ) + 384 * Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2) +
            Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2) := by
            gcongr
      _ = B * (M : ℝ) * (2310 * τ * r ^ (5 / 3 : ℝ) + 385 * Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2) := by ring
  have hstep1 : r ^ 2 * lam ^ 2 ≤
      2310 * B * τ * Z * (M : ℝ) * r ^ (5 / 3 : ℝ) +
      385 * B * Z * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2 := by
    have h1 := htt.trans (mul_le_mul_of_nonneg_left hsum_weyl (Nat.cast_nonneg _))
    linarith
  have habsorb : 385 * B * Z * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)) * r ^ 2 ≤ (1 / 2 : ℝ) * (r ^ 2 * lam ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hthr (sq_nonneg r)
    linarith
  have hstep2 : r ^ 2 * lam ^ 2 ≤ 4620 * B * τ * Z * (M : ℝ) * r ^ (5 / 3 : ℝ) := by
    linarith
  have hfac : r ^ 2 = r ^ (1 / 3 : ℝ) * r ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_add hRpos, show (1 / 3 : ℝ) + 5 / 3 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hstep3 : r ^ (1 / 3 : ℝ) * lam ^ 2 ≤ 4620 * B * τ * Z * (M : ℝ) := by
    have h53pos : 0 < r ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hRpos _
    rw [hfac, mul_right_comm] at hstep2
    exact le_of_mul_le_mul_right hstep2 h53pos
  have hcube := pow_le_pow_left₀ (by positivity) hstep3 3
  have hlhs : (r ^ (1 / 3 : ℝ) * lam ^ 2) ^ 3 = r * lam ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hRpos.le]
    norm_num
    ring
  rw [hlhs] at hcube
  calc
    r * lam ^ 6 ≤ (4620 * B * τ * Z * (M : ℝ)) ^ 3 := hcube
    _ = (4620 * B * τ) ^ 3 * Z ^ 3 * (M : ℝ) ^ 3 := by ring


private theorem hypArcWeight_le_one (M : ℕ) (Qmax γ θ : ℝ) (hγ : 0 ≤ γ) :
    hypArcWeight M Qmax γ θ ≤ 1 := by
  unfold hypArcWeight
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  intro w hw
  rcases hw with rfl | ⟨q, hq1, _, a, _, rfl⟩
  · norm_num
  · have hge1 : (1 : ℝ) ≤ (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) := by
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| by positivity]
    exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr hγ)

private theorem norm_full_cubic_le_M (P : Polynomial ℤ) (M : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ (M : ℝ) := by
  calc
    ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ ∑ n ∈ Icc 1 M, ‖phaseExp (evalPhase P) θ n‖ :=
      norm_sum_le _ _
    _ = ∑ _n ∈ Icc 1 M, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold phaseExp
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((evalPhase P n : ℤ) : ℂ) * (θ : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    _ = (M : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : M + 1 - 1 = M := by omega
      rw [this]

/-- Global pointwise hyperbolic major-arc envelope for the complete cubic Weyl sum,
derived unconditionally from `cubic_weyl_outside_hypArc` (with zero extra major-arc asymptotics). -/
theorem cubic_weyl_hypArcWeight_envelope (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ θ : ℝ,
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤
        B * (M : ℝ) ^ ε * (M : ℝ) *
          (hypArcWeight M (M : ℝ) (1 / 4) θ + (M : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C, hC, H⟩ := cubic_weyl_outside_hypArc P hP ε hε
  refine ⟨max 2 (2 * C), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro M hM θ
  let B : ℝ := max 2 (2 * C)
  have hB2 : (2 : ℝ) ≤ B := le_max_left _ _
  have hB2C : 2 * C ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMe : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  let w : ℝ := hypArcWeight M (M : ℝ) (1 / 4) θ
  have hw0 : 0 ≤ w := hypArcWeight_nonneg M (M : ℝ) (1 / 4) θ (by norm_num)
  have hw1 : w ≤ 1 := hypArcWeight_le_one M (M : ℝ) (1 / 4) θ (by norm_num)
  by_cases harc : inHypArc M (M : ℝ) θ
  · obtain ⟨q0, hq01, hq0M, a0, ha0⟩ := harc
    have hval_pos : 0 < (q0 : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a0 : ℝ) / q0|) := by
      have hq : (1 : ℝ) ≤ q0 := by exact_mod_cast hq01
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a0 : ℝ) / q0| by positivity]
    have hw_lb : (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤ w := by
      have h1 : (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          ((q0 : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a0 : ℝ) / q0|)) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hval_pos ha0 (by norm_num)
      exact h1.trans (le_hypArcWeight M (M : ℝ) (1 / 4) θ (by norm_num) q0 hq01 hq0M a0 ha0)
    have hw_pos : 0 < w := lt_of_lt_of_le (Real.rpow_pos_of_pos hMpos _) hw_lb
    let Q : ℝ := (1 / w) ^ (4 : ℕ)
    have hQ_ge1 : 1 ≤ Q := by
      unfold Q
      exact one_le_pow₀ ((one_le_div hw_pos).mpr hw1)
    have hQ_leM : Q ≤ (M : ℝ) := by
      unfold Q
      have hinv : 1 / w ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ hw_pos]
        have hmul : (M : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add hMpos]
          norm_num
        nlinarith [Real.rpow_pos_of_pos hMpos (1 / 4 : ℝ)]
      have hpow := pow_le_pow_left₀ (by positivity) hinv 4
      have hrhs : ((M : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (M : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
        norm_num
      rwa [hrhs] at hpow
    have hQ_rpow : Q ^ (-(1 / 4 : ℝ)) = w := by
      unfold Q
      rw [← Real.rpow_natCast (1 / w) 4, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one, inv_inv]
    by_cases hQ2 : Q < 2
    · have hw_half : (1 / 2 : ℝ) ≤ w := by
        by_contra hlt
        have hwlt : w < 1 / 2 := lt_of_not_ge hlt
        have hgt : (2 : ℝ) < 1 / w := (lt_div_iff₀ hw_pos).mpr (by linarith)
        have hpow : (2 : ℝ) ^ (4 : ℕ) < (1 / w) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        linarith
      calc
        ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤ (M : ℝ) := norm_full_cubic_le_M P M θ
        _ = 2 * 1 * (M : ℝ) * (1 / 2 : ℝ) := by ring
        _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * w := by gcongr
        _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * (w + (M : ℝ) ^ (-(1 / 4 : ℝ))) := by
          gcongr
          linarith [Real.rpow_pos_of_pos hMpos (-(1 / 4 : ℝ))]
    · have hQge2 : 2 ≤ Q := le_of_not_gt hQ2
      let Q' : ℝ := Q / 2
      have hQ'1 : 1 ≤ Q' := by unfold Q'; linarith
      have hQ'M : Q' ≤ (M : ℝ) := by unfold Q'; linarith
      have hnot : ¬ inHypArc M Q' θ := by
        rintro ⟨q, hq1, hqQ', a, ha⟩
        have hqM : (q : ℝ) ≤ (M : ℝ) := hqQ'.trans hQ'M
        have haM : (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) ≤ (M : ℝ) := ha.trans hQ'M
        have hv_pos : 0 < (q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|) := by
          have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
          nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 * |θ - (a : ℝ) / q| by positivity]
        have hle1 : Q' ^ (-(1 / 4 : ℝ)) ≤
            ((q : ℝ) * (1 + (M : ℝ) ^ 3 * |θ - (a : ℝ) / q|)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hv_pos ha (by norm_num)
        have hle2 : Q' ^ (-(1 / 4 : ℝ)) ≤ w :=
          hle1.trans (le_hypArcWeight M (M : ℝ) (1 / 4) θ (by norm_num) q hq1 hqM a haM)
        have hlt : Q ^ (-(1 / 4 : ℝ)) < Q' ^ (-(1 / 4 : ℝ)) := by
          have hQ'lt : Q' < Q := by unfold Q'; linarith
          exact Real.rpow_lt_rpow_of_neg (by linarith) hQ'lt (by norm_num)
        linarith [hQ_rpow]
      have hweyl := H M hM Q' hQ'1 hQ'M θ hnot
      have hQ'_rpow : Q' ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) * w := by
        unfold Q'
        rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, hQ_rpow, mul_comm]
      have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc
        ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖
            ≤ C * (M : ℝ) ^ ε * (M : ℝ) * Q' ^ (-(1 / 4 : ℝ)) := hweyl
        _ = (C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (M : ℝ) ^ ε * (M : ℝ) * w := by rw [hQ'_rpow]; ring
        _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * w := by
          have hCB : C * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ B := by nlinarith
          gcongr
        _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * (w + (M : ℝ) ^ (-(1 / 4 : ℝ))) := by
          gcongr
          linarith [Real.rpow_pos_of_pos hMpos (-(1 / 4 : ℝ))]
  · have hweyl := H M hM (M : ℝ) hM1 le_rfl θ harc
    calc
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖
          ≤ C * (M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) := hweyl
      _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hCB : C ≤ B := by linarith
        gcongr
      _ ≤ B * (M : ℝ) ^ ε * (M : ℝ) * (w + (M : ℝ) ^ (-(1 / 4 : ℝ))) := by
        gcongr
        linarith

private theorem quartic_geom_const_le :
    1 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) + 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 4 : ℝ)))) ≤ 2000 := by
  have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 7 / 8 := by
    have hpow : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (7 / 8 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) hpow
  have h2 : (2 : ℝ) ^ (-(1 - (1 / 4 : ℝ))) ≤ 3 / 5 := by
    have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (3 / 5 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have heq : -(1 - (1 / 4 : ℝ)) = -(3 / 4 : ℝ) := by norm_num
    rw [heq]
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) hpow
  have hp1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
  have hp2 : 0 < 1 - (2 : ℝ) ^ (-(1 - (1 / 4 : ℝ))) := by linarith
  have hd1 : 1 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 8 := by
    rw [div_le_iff₀ hp1]; linarith
  have hd2 : 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 4 : ℝ)))) ≤ 1920 := by
    rw [div_le_iff₀ hp2]; linarith
  linarith

/-- End-to-end unconditional TT* + Weyl + Fejér large-sieve eighth-moment bound
for separated high-amplitude sets above the Weyl minor-arc threshold `Z^(1/2) M^(3/8 + ε/16)`. -/
theorem tt_star_weyl_large_values (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∀ R : Finset ℝ, ∀ lam : ℝ, 0 ≤ lam →
      (∀ α ∈ R, 0 ≤ α ∧ α < 1) →
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) →
      (∀ α ∈ R, lam ≤ ‖∑ n ∈ A, phaseExp (evalPhase P) α n‖) →
      K * (M : ℝ) ^ (ε / 8) * (A.card : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) ≤ lam ^ 2 →
      ((R.card : ℝ) / (M : ℝ) ^ 3) * lam ^ 8 ≤ C * (M : ℝ) ^ ε * (M : ℝ) * (A.card : ℝ) ^ 4 := by
  obtain ⟨B, hB, HB⟩ := cubic_weyl_hypArcWeight_envelope P hP (ε / 8) (by positivity)
  obtain ⟨D, hD, HD⟩ := uniform_maxDivisor (ε / 8) (by positivity)
  refine ⟨(4000 * B * D) ^ 4, 770 * B, by positivity, by positivity, ?_⟩
  intro M hM A hA R lam hlam hI hsep hlarge hthr
  by_cases hRempty : R = ∅
  · subst hRempty
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    positivity
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hRempty)
  let r : ℝ := R.card
  let Z : ℝ := A.card
  let τ : ℝ := maxDivisor (M ^ 3)
  have htt := tt_star_bound P M A hA R lam hlam hlarge
  have hkern := weighted_major_arc_kernel_general M hM1 (M : ℝ) (1 / 4) hM1r
    (by norm_num) (by norm_num) R hI hsep
  have h2m : (2 : ℝ) - 1 / 4 = 7 / 4 := by norm_num
  rw [h2m] at hkern
  have hzero_le : 384 * ((min r (M : ℝ)) ^ (7 / 4 : ℝ) / (M : ℝ) ^ 3) * r ^ 2 ≤
      384 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2 := by
    have hmin_le : (min r (M : ℝ)) ^ (7 / 4 : ℝ) ≤ (M : ℝ) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow (le_min (Nat.cast_nonneg _) hMpos.le) (min_le_right _ _) (by norm_num)
    have hdiv : (M : ℝ) ^ (7 / 4 : ℝ) / (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hpow : (M : ℝ) ^ (7 / 4 : ℝ) / (M : ℝ) ^ 3 = (M : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_sub hMpos]
        congr 1; norm_num
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le hM1r (by norm_num)
    have hfrac : (min r (M : ℝ)) ^ (7 / 4 : ℝ) / (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (div_le_div_of_nonneg_right hmin_le (by positivity)).trans hdiv
    gcongr
  have hkern_clean : ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M (M : ℝ) (1 / 4) (α - β) ≤
      2000 * τ * r ^ (7 / 4 : ℝ) + 384 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2 := by
    have hnn : 0 ≤ τ * r ^ (7 / 4 : ℝ) := by positivity
    have hc := quartic_geom_const_le
    have h1 : (1 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) + 768 / (1 - (2 : ℝ) ^ (-(1 - (1 / 4 : ℝ))))) *
        τ * r ^ (7 / 4 : ℝ) ≤ 2000 * τ * r ^ (7 / 4 : ℝ) := by nlinarith
    linarith
  have hsum_weyl : ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) (α - β) n‖ ≤
      B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
        (2000 * τ * r ^ (7 / 4 : ℝ) + 385 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2) := by
    calc
      ∑ α ∈ R, ∑ β ∈ R, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) (α - β) n‖
          ≤ ∑ α ∈ R, ∑ β ∈ R, (B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
              (hypArcWeight M (M : ℝ) (1 / 4) (α - β) + (M : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => HB M hM (α - β)
      _ = B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
            ((∑ α ∈ R, ∑ β ∈ R, hypArcWeight M (M : ℝ) (1 / 4) (α - β)) +
              (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            unfold r
            ring
      _ ≤ B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
            ((2000 * τ * r ^ (7 / 4 : ℝ) + 384 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2) +
              (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2) := by gcongr
      _ = B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
            (2000 * τ * r ^ (7 / 4 : ℝ) + 385 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2) := by ring
  have hM34 : (M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) = (M : ℝ) ^ (3 / 4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hMpos]
    congr 1; norm_num
  have hstep1 : r ^ 2 * lam ^ 2 ≤
      2000 * B * τ * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) * r ^ (7 / 4 : ℝ) +
      385 * B * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) ^ (3 / 4 : ℝ) * r ^ 2 := by
    have h1 := htt.trans (mul_le_mul_of_nonneg_left hsum_weyl (Nat.cast_nonneg _))
    have heq : Z * (B * (M : ℝ) ^ (ε / 8) * (M : ℝ) *
        (2000 * τ * r ^ (7 / 4 : ℝ) + 385 * (M : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ 2)) =
        2000 * B * τ * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) * r ^ (7 / 4 : ℝ) +
        385 * B * (M : ℝ) ^ (ε / 8) * Z * ((M : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ))) * r ^ 2 := by ring
    rw [heq, hM34] at h1
    exact h1
  have habsorb : 385 * B * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) ^ (3 / 4 : ℝ) * r ^ 2 ≤
      (1 / 2 : ℝ) * (r ^ 2 * lam ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hthr (sq_nonneg r)
    linarith
  have hstep2 : r ^ 2 * lam ^ 2 ≤
      4000 * B * τ * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) * r ^ (7 / 4 : ℝ) := by linarith
  have hfac : r ^ 2 = r ^ (1 / 4 : ℝ) * r ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hRpos, show (1 / 4 : ℝ) + 7 / 4 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hstep3 : r ^ (1 / 4 : ℝ) * lam ^ 2 ≤ 4000 * B * τ * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) := by
    have h74pos : 0 < r ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hRpos _
    rw [hfac, mul_right_comm] at hstep2
    exact le_of_mul_le_mul_right hstep2 h74pos
  have htau : τ ≤ D * (M : ℝ) ^ (ε / 8) := HD M hM1
  have hstep4 : r ^ (1 / 4 : ℝ) * lam ^ 2 ≤ 4000 * B * D * (M : ℝ) ^ (ε / 4) * Z * (M : ℝ) := by
    have hMe2 : (M : ℝ) ^ (ε / 8) * (M : ℝ) ^ (ε / 8) = (M : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_add hMpos]
      congr 1; ring
    calc
      r ^ (1 / 4 : ℝ) * lam ^ 2 ≤ 4000 * B * τ * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) := hstep3
      _ ≤ 4000 * B * (D * (M : ℝ) ^ (ε / 8)) * (M : ℝ) ^ (ε / 8) * Z * (M : ℝ) := by gcongr
      _ = 4000 * B * D * ((M : ℝ) ^ (ε / 8) * (M : ℝ) ^ (ε / 8)) * Z * (M : ℝ) := by ring
      _ = 4000 * B * D * (M : ℝ) ^ (ε / 4) * Z * (M : ℝ) := by rw [hMe2]
  have hpow4 := pow_le_pow_left₀ (by positivity) hstep4 4
  have hlhs : (r ^ (1 / 4 : ℝ) * lam ^ 2) ^ (4 : ℕ) = r * lam ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hRpos.le]
    norm_num
    ring
  have hrhs : (4000 * B * D * (M : ℝ) ^ (ε / 4) * Z * (M : ℝ)) ^ (4 : ℕ) =
      (4000 * B * D) ^ 4 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * Z ^ 4 := by
    have hMe4 : ((M : ℝ) ^ (ε / 4)) ^ (4 : ℕ) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      congr 1; push_cast; ring
    calc
      (4000 * B * D * (M : ℝ) ^ (ε / 4) * Z * (M : ℝ)) ^ (4 : ℕ)
          = (4000 * B * D) ^ 4 * ((M : ℝ) ^ (ε / 4)) ^ (4 : ℕ) * (M : ℝ) ^ 4 * Z ^ 4 := by ring
      _ = (4000 * B * D) ^ 4 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * Z ^ 4 := by rw [hMe4]
  rw [hlhs, hrhs] at hpow4
  have hdiv := div_le_div_of_nonneg_right hpow4 (show (0 : ℝ) ≤ (M : ℝ) ^ 3 by positivity)
  have heq_l : r * lam ^ 8 / (M : ℝ) ^ 3 = (r / (M : ℝ) ^ 3) * lam ^ 8 := by ring
  have heq_r : (4000 * B * D) ^ 4 * (M : ℝ) ^ ε * (M : ℝ) ^ 4 * Z ^ 4 / (M : ℝ) ^ 3 =
      (4000 * B * D) ^ 4 * (M : ℝ) ^ ε * (M : ℝ) * Z ^ 4 := by
    field_simp [hMpos.ne']
  rwa [heq_l, heq_r] at hdiv

/-- Odd/even grid maximum sampling lemma: for any continuous nonnegative function `f : ℝ → ℝ`
with `f 0 = f 1` and any grid resolution `N ≥ 1`, the continuous high-amplitude integral
`∫_0^1 (if lam_lo < f t then (f t)^p else 0) dt` is bounded by `(1/N)` times the sum over
**two** `1/N`-separated finite sets `R1, R2 ⊆ [0, 1)` where `f > lam_lo`. -/
theorem odd_even_grid_max_sampling (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) (hper : f 0 = f 1) (N : ℕ) (hN : 1 ≤ N)
    (lam_lo : ℝ) (p : ℕ) :
    ∃ R1 R2 : Finset ℝ,
      (∀ α ∈ R1, 0 ≤ α ∧ α < 1) ∧
      (∀ α ∈ R2, 0 ≤ α ∧ α < 1) ∧
      (∀ α ∈ R1, ∀ β ∈ R1, α ≠ β → (1 : ℝ) / (N : ℝ) ≤ |α - β|) ∧
      (∀ α ∈ R2, ∀ β ∈ R2, α ≠ β → (1 : ℝ) / (N : ℝ) ≤ |α - β|) ∧
      (∀ α ∈ R1, lam_lo < f α) ∧
      (∀ α ∈ R2, lam_lo < f α) ∧
      (∫ t in (0 : ℝ)..1, if lam_lo < f t then (f t) ^ p else 0) ≤
        (1 / (N : ℝ)) * (∑ α ∈ R1, (f α) ^ p + ∑ α ∈ R2, (f α) ^ p) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let a : ℕ → ℝ := fun j => (j : ℝ) / (N : ℝ)
  have ha_le : ∀ j, a j ≤ a (j + 1) := fun j => by
    dsimp [a]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hNpos.le
  have hmax : ∀ j : ℕ, ∃ x ∈ Set.Icc (a j) (a (j + 1)),
      ∀ t ∈ Set.Icc (a j) (a (j + 1)), f t ≤ f x := by
    intro j
    obtain ⟨x, hx, hmx⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (ha_le j)) hf.continuousOn
    exact ⟨x, hx, fun t ht => hmx ht⟩
  choose α hα_mem hα_max using hmax
  let β : ℕ → ℝ := fun j => if j = N - 1 ∧ α j = 1 then 0 else α j
  have hfβ : ∀ j, f (β j) = f (α j) := by
    intro j
    dsimp [β]
    split_ifs with h
    · rw [h.2, hper]
    · rfl
  have hβ_I : ∀ j < N, 0 ≤ β j ∧ β j < 1 := by
    intro j hj
    dsimp [β]
    split_ifs with h
    · exact ⟨le_rfl, by norm_num⟩
    · have h0 : 0 ≤ α j := (div_nonneg (Nat.cast_nonneg j) hNpos.le).trans (hα_mem j).1
      have h1 : α j ≤ a (j + 1) := (hα_mem j).2
      by_cases hjlast : j = N - 1
      · have hne1 : α j ≠ 1 := fun heq => h ⟨hjlast, heq⟩
        have hle1 : α j ≤ 1 := by
          have : a (j + 1) = 1 := by
            dsimp [a]; rw [show j + 1 = N by omega, div_self hNpos.ne']
          linarith
        exact ⟨h0, lt_of_le_of_ne hle1 hne1⟩
      · have hlt : a (j + 1) < 1 := by
          dsimp [a]
          rw [div_lt_one hNpos]
          exact_mod_cast (show j + 1 < N by omega)
        exact ⟨h0, lt_of_le_of_lt h1 hlt⟩
  let g : ℝ → ℝ := fun t => if lam_lo < f t then (f t) ^ p else 0
  have hopen : MeasurableSet {t : ℝ | lam_lo < f t} :=
    (isOpen_lt continuous_const hf).measurableSet
  have hg_eq : g = Set.indicator {t : ℝ | lam_lo < f t} (fun t => (f t) ^ p) := by
    ext t; simp [g, Set.indicator]
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v := by
    intro u v
    rw [hg_eq]
    have hcont : IntervalIntegrable (fun t => (f t) ^ p) MeasureTheory.volume u v :=
      (hf.pow p).intervalIntegrable u v
    exact ⟨hcont.1.indicator hopen, hcont.2.indicator hopen⟩
  have hsum_int : (∫ t in (0 : ℝ)..1, g t) =
      ∑ j ∈ Finset.range N, ∫ t in a j..a (j + 1), g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (a := a) (n := N) (fun k _ => hg_int (a k) (a (k + 1)))
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a N = 1 := by simp [a, div_self hNpos.ne']
    rw [ha0, haN] at h
    exact h.symm
  have hcell : ∀ j ∈ Finset.range N,
      (∫ t in a j..a (j + 1), g t) ≤
        (1 / (N : ℝ)) * (if lam_lo < f (β j) then (f (β j)) ^ p else 0) := by
    intro j _
    rw [hfβ j]
    have hstep : a (j + 1) - a j = 1 / (N : ℝ) := by
      dsimp [a]; push_cast; ring
    by_cases hgt : lam_lo < f (α j)
    · simp only [hgt, ↓reduceIte]
      have hle : ∀ t ∈ Set.Icc (a j) (a (j + 1)), g t ≤ (f (α j)) ^ p := by
        intro t ht
        dsimp [g]
        split_ifs
        · exact pow_le_pow_left₀ (hf0 t) (hα_max j t ht) p
        · exact pow_nonneg (hf0 (α j)) p
      have hint := intervalIntegral.integral_mono_on (ha_le j) (hg_int _ _)
        intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep] at hint
      exact hint
    · simp only [hgt, ↓reduceIte, mul_zero]
      have hle : ∀ t ∈ Set.Icc (a j) (a (j + 1)), g t ≤ 0 := by
        intro t ht
        dsimp [g]
        have hnot : ¬ (lam_lo < f t) := by
          have := hα_max j t ht
          linarith
        simp only [hnot, ↓reduceIte, le_rfl]
      have hint := intervalIntegral.integral_mono_on (ha_le j) (hg_int _ _)
        intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hint
      exact hint
  let J1 := (Finset.range N).filter fun j =>
    lam_lo < f (β j) ∧ Even j ∧ ¬ (j = N - 1 ∧ α (N - 1) = 1)
  let J2 := (Finset.range N).filter fun j =>
    lam_lo < f (β j) ∧ (¬ Even j ∨ (j = N - 1 ∧ α (N - 1) = 1))
  have hJ1_sep : ∀ j1 ∈ J1, ∀ j2 ∈ J1, j1 ≠ j2 → (1 : ℝ) / (N : ℝ) ≤ |β j1 - β j2| := by
    intro j1 hj1 j2 hj2 hne
    obtain ⟨_, _, he1, hn1⟩ := mem_filter.mp hj1
    obtain ⟨_, _, he2, hn2⟩ := mem_filter.mp hj2
    have hβ1 : β j1 = α j1 := by
      dsimp [β]
      have hnot : ¬ (j1 = N - 1 ∧ α j1 = 1) := by rintro ⟨rfl, h⟩; exact hn1 ⟨rfl, h⟩
      simp only [hnot, ↓reduceIte]
    have hβ2 : β j2 = α j2 := by
      dsimp [β]
      have hnot : ¬ (j2 = N - 1 ∧ α j2 = 1) := by rintro ⟨rfl, h⟩; exact hn2 ⟨rfl, h⟩
      simp only [hnot, ↓reduceIte]
    rw [hβ1, hβ2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : j1 + 2 ≤ j2 := by
        obtain ⟨k1, hk1⟩ := he1; obtain ⟨k2, hk2⟩ := he2; omega
      have h1 : α j1 ≤ ((j1 + 1 : ℕ) : ℝ) / (N : ℝ) := (hα_mem j1).2
      have h2 : (j2 : ℝ) / (N : ℝ) ≤ α j2 := (hα_mem j2).1
      have hd : (1 : ℝ) / (N : ℝ) ≤ α j2 - α j1 := by
        have : ((j1 + 1 : ℕ) : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast hgap
        have : (1 : ℝ) / (N : ℝ) ≤ (j2 : ℝ) / (N : ℝ) - ((j1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith [div_pos one_pos hNpos])]
      exact hd
    · have hgap : j2 + 2 ≤ j1 := by
        obtain ⟨k1, hk1⟩ := he1; obtain ⟨k2, hk2⟩ := he2; omega
      have h1 : α j2 ≤ ((j2 + 1 : ℕ) : ℝ) / (N : ℝ) := (hα_mem j2).2
      have h2 : (j1 : ℝ) / (N : ℝ) ≤ α j1 := (hα_mem j1).1
      have hd : (1 : ℝ) / (N : ℝ) ≤ α j1 - α j2 := by
        have : ((j2 + 1 : ℕ) : ℝ) + 1 ≤ (j1 : ℝ) := by exact_mod_cast hgap
        have : (1 : ℝ) / (N : ℝ) ≤ (j1 : ℝ) / (N : ℝ) - ((j2 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      rw [abs_of_nonneg (by linarith [div_pos one_pos hNpos])]
      exact hd
  have hJ2_sep : ∀ j1 ∈ J2, ∀ j2 ∈ J2, j1 ≠ j2 → (1 : ℝ) / (N : ℝ) ≤ |β j1 - β j2| := by
    suffices hord : ∀ j1 ∈ J2, ∀ j2 ∈ J2, j1 < j2 → (1 : ℝ) / (N : ℝ) ≤ |β j1 - β j2| by
      intro j1 hj1 j2 hj2 hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hord j1 hj1 j2 hj2 hlt
      · rw [abs_sub_comm]; exact hord j2 hj2 j1 hj1 hgt
    intro j1 hj1 j2 hj2 hlt
    obtain ⟨_, _, hcond1⟩ := mem_filter.mp hj1
    obtain ⟨hj2N, _, hcond2⟩ := mem_filter.mp hj2
    have hj1lt : j1 < N - 1 := by have := mem_range.mp hj2N; omega
    have hodd1 : ¬ Even j1 := by
      rcases hcond1 with h | ⟨heq, _⟩
      · exact h
      · omega
    have hβ1 : β j1 = α j1 := by
      dsimp [β]
      have hnot : ¬ (j1 = N - 1 ∧ α j1 = 1) := by omega
      simp only [hnot, ↓reduceIte]
    have hj1_pos : 1 ≤ j1 := by
      by_contra h0
      have : j1 = 0 := by omega
      subst this
      exact hodd1 Even.zero
    by_cases hlast : j2 = N - 1 ∧ α (N - 1) = 1
    · have hβ2 : β j2 = 0 := by
        dsimp [β]
        rw [hlast.1]
        simp only [hlast.2, and_self, ↓reduceIte]
      rw [hβ1, hβ2, sub_zero]
      have h1 : (1 : ℝ) / (N : ℝ) ≤ α j1 := by
        have := (hα_mem j1).1
        have : (1 : ℝ) / (N : ℝ) ≤ (j1 : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hj1_pos) hNpos.le
        linarith
      rw [abs_of_nonneg (by linarith [div_pos one_pos hNpos])]
      exact h1
    · have hodd2 : ¬ Even j2 := by
        rcases hcond2 with h | h
        · exact h
        · exact False.elim (hlast h)
      have hβ2 : β j2 = α j2 := by
        dsimp [β]
        have hnot : ¬ (j2 = N - 1 ∧ α j2 = 1) := by rintro ⟨rfl, h⟩; exact hlast ⟨rfl, h⟩
        simp only [hnot, ↓reduceIte]
      rw [hβ1, hβ2]
      have hgap : j1 + 2 ≤ j2 := by
        obtain ⟨k1, hk1⟩ := Nat.not_even_iff_odd.mp hodd1
        obtain ⟨k2, hk2⟩ := Nat.not_even_iff_odd.mp hodd2
        omega
      have h1 : α j1 ≤ ((j1 + 1 : ℕ) : ℝ) / (N : ℝ) := (hα_mem j1).2
      have h2 : (j2 : ℝ) / (N : ℝ) ≤ α j2 := (hα_mem j2).1
      have hd : (1 : ℝ) / (N : ℝ) ≤ α j2 - α j1 := by
        have : ((j1 + 1 : ℕ) : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast hgap
        have : (1 : ℝ) / (N : ℝ) ≤ (j2 : ℝ) / (N : ℝ) - ((j1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith [div_pos one_pos hNpos])]
      exact hd
  refine ⟨J1.image β, J2.image β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hβ_I j (mem_range.mp (mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hβ_I j (mem_range.mp (mem_filter.mp hj).1)
  · intro x hx y hy hne
    obtain ⟨j1, hj1, rfl⟩ := mem_image.mp hx
    obtain ⟨j2, hj2, rfl⟩ := mem_image.mp hy
    exact hJ1_sep j1 hj1 j2 hj2 (fun heq => hne (by rw [heq]))
  · intro x hx y hy hne
    obtain ⟨j1, hj1, rfl⟩ := mem_image.mp hx
    obtain ⟨j2, hj2, rfl⟩ := mem_image.mp hy
    exact hJ2_sep j1 hj1 j2 hj2 (fun heq => hne (by rw [heq]))
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2.1
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2.1
  · have hinj1 : Set.InjOn β ↑J1 := by
      intro j1 hj1 j2 hj2 heq
      by_contra hne
      have hsep := hJ1_sep j1 hj1 j2 hj2 hne
      rw [heq, sub_self, abs_zero] at hsep
      linarith [div_pos one_pos hNpos]
    have hinj2 : Set.InjOn β ↑J2 := by
      intro j1 hj1 j2 hj2 heq
      by_contra hne
      have hsep := hJ2_sep j1 hj1 j2 hj2 hne
      rw [heq, sub_self, abs_zero] at hsep
      linarith [div_pos one_pos hNpos]
    rw [sum_image (fun x hx y hy => hinj1 hx hy), sum_image (fun x hx y hy => hinj2 hx hy)]
    have hdisj : Disjoint J1 J2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨_, _, he, hn⟩ := mem_filter.mp hj1
      obtain ⟨_, _, hcond⟩ := mem_filter.mp hj2
      rcases hcond with hne | hlast
      · exact hne he
      · exact hn hlast
    have hunion : J1 ∪ J2 = (Finset.range N).filter fun j => lam_lo < f (β j) := by
      ext j
      simp only [J1, J2, mem_union, mem_filter]
      tauto
    rw [← sum_union hdisj, hunion, sum_filter]
    calc
      (∫ t in (0 : ℝ)..1, g t) = ∑ j ∈ Finset.range N, ∫ t in a j..a (j + 1), g t := hsum_int
      _ ≤ ∑ j ∈ Finset.range N,
            (1 / (N : ℝ)) * (if lam_lo < f (β j) then (f (β j)) ^ p else 0) :=
          sum_le_sum hcell
      _ = (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
            if lam_lo < f (β j) then (f (β j)) ^ p else 0 := by
          rw [← mul_sum]

/-- Dyadic shell summation for an `L⁶` large-values bound: because `8 - 6 = 2 > 0`,
the dyadic geometric series converges with **zero logarithmic loss**. -/
theorem dyadic_l6_sum_le (R : Finset ℝ) (f : ℝ → ℝ) (lam_lo U L6 : ℝ)
    (hlo : 0 < lam_lo) (hL6 : 0 ≤ L6)
    (hR : ∀ α ∈ R, lam_lo < f α ∧ f α ≤ U)
    (hLV : ∀ S ⊆ R, ∀ lam : ℝ, lam_lo ≤ lam → (∀ α ∈ S, lam ≤ f α) →
      (S.card : ℝ) * lam ^ 6 ≤ L6) :
    ∑ α ∈ R, (f α) ^ 8 ≤ 86 * L6 * U ^ 2 := by
  classical
  by_cases hRempty : R = ∅
  · subst hRempty; simp; positivity
  obtain ⟨α0, hα0⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
  have hUpos : 0 < U := lt_trans hlo (lt_of_lt_of_le (hR α0 hα0).1 (hR α0 hα0).2)
  obtain ⟨K, hK⟩ := exists_nat_gt (U / lam_lo)
  have hUK : U / (2 : ℝ) ^ (K + 1) ≤ lam_lo := by
    have hKlt : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have : K < 2 ^ (K + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have h1 : U / lam_lo < (2 : ℝ) ^ (K + 1) := lt_trans hK hKlt
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hlo).mp h1
    linarith
  let shell : ℕ → Finset ℝ := fun k =>
    R.filter fun α => U / (2 : ℝ) ^ (k + 1) < f α ∧ f α ≤ U / (2 : ℝ) ^ k
  have hcov : R ⊆ (Finset.range (K + 1)).biUnion shell := by
    intro α hα
    have hloα : lam_lo < f α := (hR α hα).1
    have hhiα : f α ≤ U := (hR α hα).2
    have hex : ∃ k : ℕ, U / (2 : ℝ) ^ (k + 1) < f α := ⟨K, lt_of_le_of_lt hUK hloα⟩
    let k := Nat.find hex
    have hk_spec : U / (2 : ℝ) ^ (k + 1) < f α := Nat.find_spec hex
    have hk_le : k ≤ K := Nat.find_min' hex (lt_of_le_of_lt hUK hloα)
    have hk_hi : f α ≤ U / (2 : ℝ) ^ k := by
      cases hk_eq : k with
      | zero => simpa using hhiα
      | succ m =>
        have hlt : m < Nat.find hex := by omega
        have hnot := Nat.find_min hex hlt
        exact le_of_not_gt hnot
    exact mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), mem_filter.mpr ⟨hα, hk_spec, hk_hi⟩⟩
  have hshell_le : ∀ k ∈ Finset.range (K + 1),
      ∑ α ∈ shell k, (f α) ^ 8 ≤ 64 * L6 * U ^ 2 * (1 / 4 : ℝ) ^ k := by
    intro k _
    let lam_k : ℝ := max lam_lo (U / (2 : ℝ) ^ (k + 1))
    have hlam_ge : lam_lo ≤ lam_k := le_max_left _ _
    have hlam_mem : ∀ α ∈ shell k, lam_k ≤ f α := by
      intro α hα
      have hαR : α ∈ R := (mem_filter.mp hα).1
      exact max_le (hR α hαR).1.le (mem_filter.mp hα).2.1.le
    have hlv := hLV (shell k) (filter_subset _ _) lam_k hlam_ge hlam_mem
    have h2lam : U / (2 : ℝ) ^ k ≤ 2 * lam_k := by
      have h1 : U / (2 : ℝ) ^ (k + 1) ≤ lam_k := le_max_right _ _
      have h2 : U / (2 : ℝ) ^ k = 2 * (U / (2 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      linarith
    have hterm : ∀ α ∈ shell k, (f α) ^ 8 ≤ 64 * lam_k ^ 6 * (U ^ 2 * (1 / 4 : ℝ) ^ k) := by
      intro α hα
      have hfpos : 0 ≤ f α := le_trans hlo.le (hR α (mem_filter.mp hα).1).1.le
      have hle : f α ≤ U / (2 : ℝ) ^ k := (mem_filter.mp hα).2.2
      have h6 : (f α) ^ 6 ≤ (2 * lam_k) ^ 6 :=
        pow_le_pow_left₀ hfpos (hle.trans h2lam) 6
      have h2 : (f α) ^ 2 ≤ (U / (2 : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ hfpos hle 2
      have h2eq : (U / (2 : ℝ) ^ k) ^ 2 = U ^ 2 * (1 / 4 : ℝ) ^ k := by
        rw [div_pow, one_div, inv_pow, div_eq_mul_inv]
        congr 1
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have h6eq : (2 * lam_k) ^ 6 = 64 * lam_k ^ 6 := by ring
      calc
        (f α) ^ 8 = (f α) ^ 6 * (f α) ^ 2 := by ring
        _ ≤ (2 * lam_k) ^ 6 * (U / (2 : ℝ) ^ k) ^ 2 :=
            mul_le_mul h6 h2 (sq_nonneg _) (by positivity)
        _ = 64 * lam_k ^ 6 * (U ^ 2 * (1 / 4 : ℝ) ^ k) := by rw [h6eq, h2eq]
    calc
      ∑ α ∈ shell k, (f α) ^ 8
          ≤ ∑ _α ∈ shell k, (64 * lam_k ^ 6 * (U ^ 2 * (1 / 4 : ℝ) ^ k)) :=
            sum_le_sum hterm
      _ = ((shell k).card : ℝ) * (64 * lam_k ^ 6 * (U ^ 2 * (1 / 4 : ℝ) ^ k)) := by
            rw [sum_const, nsmul_eq_mul]
      _ = 64 * (((shell k).card : ℝ) * lam_k ^ 6) * (U ^ 2 * (1 / 4 : ℝ) ^ k) := by ring
      _ ≤ 64 * L6 * (U ^ 2 * (1 / 4 : ℝ) ^ k) := by gcongr
      _ = 64 * L6 * U ^ 2 * (1 / 4 : ℝ) ^ k := by ring
  have hgeom : ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (K + 1) := by positivity
    have hrew : ((1 / 4 : ℝ) ^ (K + 1) - 1) / (1 / 4 - 1) =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K + 1)) := by ring
    rw [hrew]
    nlinarith
  have hdisj_shell : Set.PairwiseDisjoint (↑(Finset.range (K + 1))) shell := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    obtain ⟨_, h1lo, h1hi⟩ := mem_filter.mp h1
    obtain ⟨_, h2lo, h2hi⟩ := mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k1 + 1) ≤ (2 : ℝ) ^ k2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : U / (2 : ℝ) ^ k2 ≤ U / (2 : ℝ) ^ (k1 + 1) :=
        div_le_div_of_nonneg_left hUpos.le (by positivity) hpow
      linarith
    · have hpow : (2 : ℝ) ^ (k2 + 1) ≤ (2 : ℝ) ^ k1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : U / (2 : ℝ) ^ k1 ≤ U / (2 : ℝ) ^ (k2 + 1) :=
        div_le_div_of_nonneg_left hUpos.le (by positivity) hpow
      linarith
  calc
    ∑ α ∈ R, (f α) ^ 8
        ≤ ∑ α ∈ (Finset.range (K + 1)).biUnion shell, (f α) ^ 8 :=
          sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (K + 1), ∑ α ∈ shell k, (f α) ^ 8 :=
          sum_biUnion hdisj_shell
    _ ≤ ∑ k ∈ Finset.range (K + 1), (64 * L6 * U ^ 2 * (1 / 4 : ℝ) ^ k) :=
          sum_le_sum hshell_le
    _ = 64 * L6 * U ^ 2 * ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ k := by rw [← mul_sum]
    _ ≤ 64 * L6 * U ^ 2 * (4 / 3) := by gcongr
    _ ≤ 86 * L6 * U ^ 2 := by
          have hnn : 0 ≤ L6 * U ^ 2 := by positivity
          nlinarith

private theorem poly_wave_periodic_zero_one (P : Polynomial ℤ) (A : Finset ℕ) :
    (∑ n ∈ A, phaseExp (evalPhase P) 0 n) = (∑ n ∈ A, phaseExp (evalPhase P) 1 n) := by
  refine sum_congr rfl fun n _ => ?_
  unfold phaseExp
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((evalPhase P n : ℤ) : ℂ) =
      ((evalPhase P n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private theorem norm_poly_wave_le_card (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖ ≤ (A.card : ℝ) := by
  calc
    ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖ ≤ ∑ n ∈ A, ‖phaseExp (evalPhase P) t n‖ := norm_sum_le _ _
    _ = ∑ _n ∈ A, (1 : ℝ) := by
      refine sum_congr rfl fun n _ => ?_
      unfold phaseExp
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((evalPhase P n : ℤ) : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    _ = (A.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]

private theorem continuous_poly_wave_E (P : Polynomial ℤ) (s : Finset ℕ) :
    Continuous (fun t : ℝ => ∑ n ∈ s, phaseExp (evalPhase P) t n) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).add ih

/-- Discrete-to-continuous `L⁶` large-values integral bridge for cubic exponential sums:
any discrete `1/M^3`-separated `L⁶` large-values bound `|R| λ^6 ≤ L6` (for `λ ≥ lam_lo`)
automatically yields the continuous high-amplitude eighth-moment bound
`∫_{lam_lo < ‖K t‖} ‖K t‖^8 dt ≤ 172 * (L6 / M^3) * Z^2` with zero logarithmic loss. -/
theorem continuous_high_amp_l6_bridge (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (lam_lo L6 : ℝ) (hlo : 0 < lam_lo) (hL6 : 0 ≤ L6)
    (hLV : ∀ R : Finset ℝ, ∀ lam : ℝ, lam_lo ≤ lam →
      (∀ α ∈ R, 0 ≤ α ∧ α < 1) →
      (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) →
      (∀ α ∈ R, lam ≤ ‖∑ n ∈ A, phaseExp (evalPhase P) α n‖) →
      (R.card : ℝ) * lam ^ 6 ≤ L6) :
    (∫ t in (0 : ℝ)..1,
      if lam_lo < ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖
      then ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖ ^ 8 else 0) ≤
      172 * (L6 / (M : ℝ) ^ 3) * (A.card : ℝ) ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖
  have hf_cont : Continuous f := (continuous_poly_wave_E P A).norm
  have hf0 : ∀ t, 0 ≤ f t := fun t => norm_nonneg _
  have hper : f 0 = f 1 := congrArg norm (poly_wave_periodic_zero_one P A)
  have hN1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
  obtain ⟨R1, R2, hI1, hI2, hsep1, hsep2, hgt1, hgt2, hint⟩ :=
    odd_even_grid_max_sampling f hf_cont hf0 hper (M ^ 3) hN1 lam_lo 8
  have hsep1' : ∀ α ∈ R1, ∀ β ∈ R1, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β| := by
    intro α hα β hβ hne
    simpa [Nat.cast_pow] using hsep1 α hα β hβ hne
  have hsep2' : ∀ α ∈ R2, ∀ β ∈ R2, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β| := by
    intro α hα β hβ hne
    simpa [Nat.cast_pow] using hsep2 α hα β hβ hne
  have hS1 : ∑ α ∈ R1, (f α) ^ 8 ≤ 86 * L6 * (A.card : ℝ) ^ 2 := by
    refine dyadic_l6_sum_le R1 f lam_lo (A.card : ℝ) L6 hlo hL6
      (fun α hα => ⟨hgt1 α hα, norm_poly_wave_le_card P A α⟩) ?_
    intro S hSR lam hlam hSlarge
    exact hLV S lam hlam (fun α hα => hI1 α (hSR hα))
      (fun α hα β hβ => hsep1' α (hSR hα) β (hSR hβ)) hSlarge
  have hS2 : ∑ α ∈ R2, (f α) ^ 8 ≤ 86 * L6 * (A.card : ℝ) ^ 2 := by
    refine dyadic_l6_sum_le R2 f lam_lo (A.card : ℝ) L6 hlo hL6
      (fun α hα => ⟨hgt2 α hα, norm_poly_wave_le_card P A α⟩) ?_
    intro S hSR lam hlam hSlarge
    exact hLV S lam hlam (fun α hα => hI2 α (hSR hα))
      (fun α hα β hβ => hsep2' α (hSR hα) β (hSR hβ)) hSlarge
  have hM3pos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
  calc
    (∫ t in (0 : ℝ)..1, if lam_lo < f t then (f t) ^ 8 else 0)
        ≤ (1 / ((M ^ 3 : ℕ) : ℝ)) * (∑ α ∈ R1, (f α) ^ 8 + ∑ α ∈ R2, (f α) ^ 8) := hint
    _ = (1 / (M : ℝ) ^ 3) * (∑ α ∈ R1, (f α) ^ 8 + ∑ α ∈ R2, (f α) ^ 8) := by push_cast; rfl
    _ ≤ (1 / (M : ℝ) ^ 3) * (86 * L6 * (A.card : ℝ) ^ 2 + 86 * L6 * (A.card : ℝ) ^ 2) := by
          gcongr
    _ = 172 * (L6 / (M : ℝ) ^ 3) * (A.card : ℝ) ^ 2 := by ring

/-- Continuous high-amplitude `Z^5` closure from `tt_star_bourgain_large_values` via
odd-even grid maximum sampling + dyadic `L⁶` summation (zero logarithmic loss). -/
theorem continuous_high_amp_bourgain_z5 (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (Qmax B : ℝ) (hQ1 : 1 ≤ Qmax) (hQmax : Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ)) (hB : 0 < B)
    (hweyl : ∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤
      B * (M : ℝ) * (hypArcWeight M Qmax (1 / 3) θ + Qmax ^ (-(1 / 3 : ℝ)))) :
    let lam_thr : ℝ := Real.sqrt (770 * B * (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)))
    (∫ t in (0 : ℝ)..1,
      if lam_thr < ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖
      then ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖ ^ 8 else 0) ≤
      172 * (4620 * B * (maxDivisor (M ^ 3) : ℝ)) ^ 3 * (A.card : ℝ) ^ 5 := by
  dsimp only
  let lam_thr : ℝ := Real.sqrt (770 * B * (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)))
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := card_eq_zero.mp hA0
    subst hAe
    have hzero : (fun t : ℝ =>
        if lam_thr < ‖∑ n ∈ (∅ : Finset ℕ), phaseExp (evalPhase P) t n‖
        then ‖∑ n ∈ (∅ : Finset ℕ), phaseExp (evalPhase P) t n‖ ^ 8 else 0) = fun _ => 0 := by
      ext t
      have hnn : 0 ≤ lam_thr := Real.sqrt_nonneg _
      have hnot : ¬ (lam_thr < 0) := not_lt.mpr hnn
      simp [hnot]
    rw [hzero, intervalIntegral.integral_zero]
    positivity
  · have hZpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hQpos : 0 < Qmax := lt_of_lt_of_le zero_lt_one hQ1
    have hrad_pos : 0 < 770 * B * (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)) := by
      have : 0 < Qmax ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hQpos _
      positivity
    have hlo : 0 < lam_thr := Real.sqrt_pos.mpr hrad_pos
    let L6 : ℝ := (4620 * B * (maxDivisor (M ^ 3) : ℝ)) ^ 3 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ 3
    have hL6_nn : 0 ≤ L6 := by positivity
    have hbridge := continuous_high_amp_l6_bridge P M hM A lam_thr L6 hlo hL6_nn (by
      intro R lam hlam hI hsep hlarge
      have hlam_nn : 0 ≤ lam := le_trans hlo.le hlam
      have hthr : 770 * B * (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)) ≤ lam ^ 2 := by
        have hsq := pow_le_pow_left₀ hlo.le hlam 2
        rw [Real.sq_sqrt hrad_pos.le] at hsq
        exact hsq
      exact tt_star_bourgain_large_values P M hM A hA Qmax B hQ1 hQmax hB.le
        hweyl R lam hlam_nn hI hsep hlarge hthr)
    have hrhs_eq : 172 * (L6 / (M : ℝ) ^ 3) * (A.card : ℝ) ^ 2 =
        172 * (4620 * B * (maxDivisor (M ^ 3) : ℝ)) ^ 3 * (A.card : ℝ) ^ 5 := by
      dsimp [L6]
      field_simp [hMpos.ne']
    rwa [hrhs_eq] at hbridge

/-- Uniform `M^ε * Z^5` continuous high-amplitude closure assuming a pointwise `1/3` hyperbolic
major-arc envelope at scale `Qmax ≤ M^(3/2)` with factor `B * M^(ε/6)`. -/
theorem continuous_high_amp_bourgain_z5_eps (P : Polynomial ℤ) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∀ Qmax : ℝ, 1 ≤ Qmax → Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ) →
      (∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase P) θ n‖ ≤
        (B * (M : ℝ) ^ (ε / 6)) * (M : ℝ) *
          (hypArcWeight M Qmax (1 / 3) θ + Qmax ^ (-(1 / 3 : ℝ)))) →
      let lam_thr : ℝ := Real.sqrt (770 * (B * (M : ℝ) ^ (ε / 6)) *
        (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)))
      (∫ t in (0 : ℝ)..1,
        if lam_thr < ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖
        then ‖∑ n ∈ A, phaseExp (evalPhase P) t n‖ ^ 8 else 0) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨D, hD, HD⟩ := uniform_maxDivisor (ε / 6) (by positivity)
  refine ⟨172 * (4620 * B * D) ^ 3, by positivity, ?_⟩
  intro M hM A hA Qmax hQ1 hQmax hweyl
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hBMpos : 0 < B * (M : ℝ) ^ (ε / 6) := by positivity
  have hmain := continuous_high_amp_bourgain_z5 P M hM1 A hA Qmax (B * (M : ℝ) ^ (ε / 6))
    hQ1 hQmax hBMpos hweyl
  dsimp only at hmain
  have htau : (maxDivisor (M ^ 3) : ℝ) ≤ D * (M : ℝ) ^ (ε / 6) := HD M hM1
  have hpow : ((M : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 6)) ^ (3 : ℕ) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    congr 1; push_cast; ring
  calc
    _ ≤ 172 * (4620 * (B * (M : ℝ) ^ (ε / 6)) * (maxDivisor (M ^ 3) : ℝ)) ^ 3 * (A.card : ℝ) ^ 5 :=
          hmain
    _ ≤ 172 * (4620 * (B * (M : ℝ) ^ (ε / 6)) * (D * (M : ℝ) ^ (ε / 6))) ^ 3 * (A.card : ℝ) ^ 5 := by
          gcongr
    _ = 172 * (4620 * B * D) ^ 3 * ((M : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 6)) ^ (3 : ℕ) *
          (A.card : ℝ) ^ 5 := by ring
    _ = 172 * (4620 * B * D) ^ 3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by rw [hpow]
end GoldbachCircleToolkit.HyperbolicMajorArcBourgain
