/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# One-Step Neumann Bootstrap and Tilted-Cauchy Exponent Optimization

This module formalizes two general finite analytic tools:

1. **Finite `ℓ² → ℓ∞` One-Step Neumann Bootstrap** for a diagonally scaled linear
   system `(D + E) b = D b₀` whose normalized off-diagonal operator
   `M = D^{-1/2} E D^{-1/2}` satisfies `‖M‖₂ ≤ ρ < 1`:
   - `scaled_residual_identity`: exact identity `(I + M) D^{1/2}(b - b₀) = -D^{1/2} T b₀`.
   - `residual_contraction`: `D`-weighted `ℓ²` residual contraction bound.
   - `one_step_coordinate_bootstrap`: coordinatewise `ℓ∞` bound for every `|b q|`.
   - `weighted_diagonal_bootstrap_sharp` and `weighted_diagonal_bootstrap`: explicit
     closed-form specialization for diagonal scaling `D r = N / (c * Q r * f r)`
     with rank-one-dominated off-diagonal entries `|E r s| ≤ C_E * f r * f s`.
2. **Tilted-Cauchy Exponent Optimization**:
   - `tiltExponent_sub_min`, `tiltExponent_ge_sqrt_two_sub`,
     `tiltExponent_eq_at_inv_sqrt_two`, `tiltExponent_eq_iff`: exact minimization
     of `z + 1 / (2 * z) - 3 / 2` over `z > 0` at `z = 1 / √2` with minimum `√2 - 3 / 2`.
   - `tiltExponent_seven_tenths`, `tiltExponent_seven_tenths_lt`,
     `tiltExponent_three_fourths`, `optimal_tiltExponent_bounds`: explicit rational
     witnesses and certified enclosure `-858 / 10000 < √2 - 3 / 2 < -857 / 10000`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators

noncomputable section

namespace GoldbachCircleToolkit.NeumannBootstrap

section L2Helpers

variable {ι : Type*} [Fintype ι]

/-- Finite Cauchy-Schwarz inequality in `Real.sqrt` / `abs` form. -/
private lemma abs_sum_mul_le_sqrt_mul_sqrt (u v : ι → ℝ) :
    |∑ q, u q * v q| ≤ Real.sqrt (∑ q, (u q) ^ 2) * Real.sqrt (∑ q, (v q) ^ 2) := by
  have hu : 0 ≤ ∑ q, (u q) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ q, (v q) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ q, u q * v q) ^ 2 ≤ (∑ q, (u q) ^ 2) * (∑ q, (v q) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  calc
    |∑ q, u q * v q| = Real.sqrt ((∑ q, u q * v q) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ q, (u q) ^ 2) * (∑ q, (v q) ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ q, (u q) ^ 2) * Real.sqrt (∑ q, (v q) ^ 2) := Real.sqrt_mul hu _

/-- Finite `ℓ²` triangle inequality for real vectors on a `Fintype`. -/
private lemma sqrt_sum_add_sq_le (u v : ι → ℝ) :
    Real.sqrt (∑ q, (u q + v q) ^ 2) ≤
      Real.sqrt (∑ q, (u q) ^ 2) + Real.sqrt (∑ q, (v q) ^ 2) := by
  have hu : 0 ≤ ∑ q, (u q) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ q, (v q) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt (∑ q, (u q) ^ 2) + Real.sqrt (∑ q, (v q) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left hrhs]
  have hexp : ∑ q, (u q + v q) ^ 2 =
      (∑ q, (u q) ^ 2) + 2 * (∑ q, u q * v q) + (∑ q, (v q) ^ 2) := by
    calc
      ∑ q, (u q + v q) ^ 2 = ∑ q, ((u q) ^ 2 + 2 * (u q * v q) + (v q) ^ 2) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      _ = (∑ q, ((u q) ^ 2 + 2 * (u q * v q))) + ∑ q, (v q) ^ 2 := Finset.sum_add_distrib
      _ = (∑ q, (u q) ^ 2) + (∑ q, 2 * (u q * v q)) + ∑ q, (v q) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ q, (u q) ^ 2) + 2 * (∑ q, u q * v q) + ∑ q, (v q) ^ 2 := by
        rw [← Finset.mul_sum]
  have hcs : ∑ q, u q * v q ≤
      Real.sqrt (∑ q, (u q) ^ 2) * Real.sqrt (∑ q, (v q) ^ 2) :=
    (le_abs_self _).trans (abs_sum_mul_le_sqrt_mul_sqrt u v)
  have hrhs_sq : (Real.sqrt (∑ q, (u q) ^ 2) + Real.sqrt (∑ q, (v q) ^ 2)) ^ 2 =
      (∑ q, (u q) ^ 2) + 2 * (Real.sqrt (∑ q, (u q) ^ 2) * Real.sqrt (∑ q, (v q) ^ 2)) +
      (∑ q, (v q) ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hexp, hrhs_sq]
  linarith

end L2Helpers

section OneStepNeumannBootstrap

variable {ι : Type*} [Fintype ι]

/-- Normalized off-diagonal operator `M = D^{-1/2} E D^{-1/2}`. -/
def normalizedOp (D : ι → ℝ) (E : ι → ι → ℝ) (q r : ι) : ℝ :=
  E q r / Real.sqrt (D q * D r)

/-- First Neumann iterate `T b₀ = D^{-1} E b₀`. -/
def firstIterate (D : ι → ℝ) (E : ι → ι → ℝ) (b0 : ι → ℝ) (q : ι) : ℝ :=
  (∑ r, E q r * b0 r) / D q

/-- Algebraic identity relating the `D^{1/2}`-scaled residual `y = D^{1/2}(b - b₀)`
to `z = D^{1/2} T b₀` via `(I + M) y = -z`. -/
lemma scaled_residual_identity
    (D : ι → ℝ) (E : ι → ι → ℝ) (b b0 : ι → ℝ)
    (hD : ∀ q, 0 < D q)
    (hsys : ∀ q, D q * b q + ∑ r, E q r * b r = D q * b0 q)
    (q : ι) :
    Real.sqrt (D q) * (b q - b0 q) =
      -(Real.sqrt (D q) * firstIterate D E b0 q) +
        (-(∑ r, normalizedOp D E q r * (Real.sqrt (D r) * (b r - b0 r)))) := by
  have hDq : 0 < D q := hD q
  have hsDq : 0 < Real.sqrt (D q) := Real.sqrt_pos.mpr hDq
  have hsum_split : ∑ r, E q r * b r =
      (∑ r, E q r * b0 r) + ∑ r, E q r * (b r - b0 r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hdiff : D q * (b q - b0 q) =
      -(∑ r, E q r * b0 r) - ∑ r, E q r * (b r - b0 r) := by
    linarith [hsys q, hsum_split]
  have hM_term :
      (∑ r, E q r * (b r - b0 r)) / Real.sqrt (D q) =
        ∑ r, normalizedOp D E q r * (Real.sqrt (D r) * (b r - b0 r)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hDr : 0 < D r := hD r
    have hsDr : 0 < Real.sqrt (D r) := Real.sqrt_pos.mpr hDr
    unfold normalizedOp
    rw [Real.sqrt_mul hDq.le]
    field_simp [hsDq.ne', hsDr.ne']
  have hTb0_term :
      (∑ r, E q r * b0 r) / Real.sqrt (D q) =
        Real.sqrt (D q) * firstIterate D E b0 q := by
    unfold firstIterate
    field_simp [hsDq.ne', hDq.ne']
    rw [Real.sq_sqrt hDq.le]
  have hLHS : (D q * (b q - b0 q)) / Real.sqrt (D q) = Real.sqrt (D q) * (b q - b0 q) := by
    field_simp [hsDq.ne']
    rw [Real.sq_sqrt hDq.le]
    ring
  calc
    Real.sqrt (D q) * (b q - b0 q)
        = (D q * (b q - b0 q)) / Real.sqrt (D q) := hLHS.symm
    _ = (-(∑ r, E q r * b0 r) - ∑ r, E q r * (b r - b0 r)) / Real.sqrt (D q) := by rw [hdiff]
    _ = -((∑ r, E q r * b0 r) / Real.sqrt (D q)) +
        (-((∑ r, E q r * (b r - b0 r)) / Real.sqrt (D q))) := by ring
    _ = -(Real.sqrt (D q) * firstIterate D E b0 q) +
        (-(∑ r, normalizedOp D E q r * (Real.sqrt (D r) * (b r - b0 r)))) := by
      rw [hTb0_term, hM_term]

/-- **Residual Contraction Theorem.**
If `(D + E) b = D b₀` and `‖D^{-1/2} E D^{-1/2}‖₂ ≤ ρ`, then
`(1 - ρ) * ‖D^{1/2}(b - b₀)‖₂ ≤ ‖D^{1/2} T b₀‖₂`. -/
theorem residual_contraction
    (D : ι → ℝ) (E : ι → ι → ℝ) (b b0 : ι → ℝ) {ρ : ℝ}
    (hD : ∀ q, 0 < D q)
    (hsys : ∀ q, D q * b q + ∑ r, E q r * b r = D q * b0 q)
    (hM : ∀ x : ι → ℝ,
      ∑ q, (∑ r, normalizedOp D E q r * x r) ^ 2 ≤ ρ ^ 2 * ∑ r, (x r) ^ 2)
    (hρ0 : 0 ≤ ρ) :
    (1 - ρ) * Real.sqrt (∑ q, D q * (b q - b0 q) ^ 2) ≤
      Real.sqrt (∑ q, D q * (firstIterate D E b0 q) ^ 2) := by
  let y : ι → ℝ := fun q => Real.sqrt (D q) * (b q - b0 q)
  let z : ι → ℝ := fun q => Real.sqrt (D q) * firstIterate D E b0 q
  let My : ι → ℝ := fun q => ∑ r, normalizedOp D E q r * y r
  have hy_sq : ∑ q, (y q) ^ 2 = ∑ q, D q * (b q - b0 q) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt (hD q).le]
  have hz_sq : ∑ q, (z q) ^ 2 = ∑ q, D q * (firstIterate D E b0 q) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [z]
    rw [mul_pow, Real.sq_sqrt (hD q).le]
  have htri : Real.sqrt (∑ q, (y q) ^ 2) ≤
      Real.sqrt (∑ q, (-z q) ^ 2) + Real.sqrt (∑ q, (-My q) ^ 2) := by
    have heq : ∑ q, (y q) ^ 2 = ∑ q, (-z q + -My q) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [y, z, My]
      rw [scaled_residual_identity D E b b0 hD hsys q]
    rw [heq]
    exact sqrt_sum_add_sq_le (fun q => -z q) (fun q => -My q)
  have hneg_z : ∑ q, (-z q) ^ 2 = ∑ q, (z q) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => neg_sq _
  have hneg_My : ∑ q, (-My q) ^ 2 = ∑ q, (My q) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => neg_sq _
  have hMy_bound : Real.sqrt (∑ q, (My q) ^ 2) ≤ ρ * Real.sqrt (∑ r, (y r) ^ 2) := by
    calc
      Real.sqrt (∑ q, (My q) ^ 2) ≤ Real.sqrt (ρ ^ 2 * ∑ r, (y r) ^ 2) :=
        Real.sqrt_le_sqrt (hM y)
      _ = Real.sqrt (ρ ^ 2) * Real.sqrt (∑ r, (y r) ^ 2) := Real.sqrt_mul (sq_nonneg ρ) _
      _ = ρ * Real.sqrt (∑ r, (y r) ^ 2) := by rw [Real.sqrt_sq hρ0]
  rw [hneg_z, hneg_My] at htri
  rw [← hy_sq, ← hz_sq]
  linarith

/-- **One-Step Coordinate Bootstrap Inequality.**
For every coordinate `q`:
`|b q| ≤ |b₀ q| + |T b₀ q| + (√(∑_r M_{qr}²) / (√(D q) * (1 - ρ))) * √(∑_r D r * (T b₀ r)²)`. -/
theorem one_step_coordinate_bootstrap
    (D : ι → ℝ) (E : ι → ι → ℝ) (b b0 : ι → ℝ) {ρ : ℝ}
    (hD : ∀ q, 0 < D q)
    (hsys : ∀ q, D q * b q + ∑ r, E q r * b r = D q * b0 q)
    (hM : ∀ x : ι → ℝ,
      ∑ q, (∑ r, normalizedOp D E q r * x r) ^ 2 ≤ ρ ^ 2 * ∑ r, (x r) ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (q : ι) :
    |b q| ≤ |b0 q| + |firstIterate D E b0 q| +
      (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / (Real.sqrt (D q) * (1 - ρ))) *
        Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) := by
  let y : ι → ℝ := fun r => Real.sqrt (D r) * (b r - b0 r)
  have hDq : 0 < D q := hD q
  have hsDq : 0 < Real.sqrt (D q) := Real.sqrt_pos.mpr hDq
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcoord :
      b q = b0 q - firstIterate D E b0 q -
        (1 / Real.sqrt (D q)) * (∑ r, normalizedOp D E q r * y r) := by
    have hid := scaled_residual_identity D E b b0 hD hsys q
    have hdiv : b q - b0 q =
        -firstIterate D E b0 q -
          (1 / Real.sqrt (D q)) * (∑ r, normalizedOp D E q r * y r) := by
      have := congrArg (fun t => t / Real.sqrt (D q)) hid
      field_simp [hsDq.ne'] at this ⊢
      linarith
    linarith
  have habs :
      |b q| ≤ |b0 q| + |firstIterate D E b0 q| +
        (1 / Real.sqrt (D q)) * |∑ r, normalizedOp D E q r * y r| := by
    rw [hcoord]
    have h1 : |b0 q - firstIterate D E b0 q -
        (1 / Real.sqrt (D q)) * (∑ r, normalizedOp D E q r * y r)| ≤
        |b0 q - firstIterate D E b0 q| +
          |(1 / Real.sqrt (D q)) * (∑ r, normalizedOp D E q r * y r)| :=
      abs_sub _ _
    have h2 : |b0 q - firstIterate D E b0 q| ≤ |b0 q| + |firstIterate D E b0 q| :=
      abs_sub _ _
    have h3 : |(1 / Real.sqrt (D q)) * (∑ r, normalizedOp D E q r * y r)| =
        (1 / Real.sqrt (D q)) * |∑ r, normalizedOp D E q r * y r| := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hsDq)]
    linarith
  have hcs : |∑ r, normalizedOp D E q r * y r| ≤
      Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) *
        Real.sqrt (∑ r, D r * (b r - b0 r) ^ 2) := by
    have hy_sq : ∑ r, (y r) ^ 2 = ∑ r, D r * (b r - b0 r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (hD r).le]
    rw [← hy_sq]
    exact abs_sum_mul_le_sqrt_mul_sqrt (fun r => normalizedOp D E q r) y
  have hres : Real.sqrt (∑ r, D r * (b r - b0 r) ^ 2) ≤
      Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ, mul_comm]
    exact residual_contraction D E b b0 hD hsys hM hρ0
  have hstep :
      (1 / Real.sqrt (D q)) * |∑ r, normalizedOp D E q r * y r| ≤
        (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / (Real.sqrt (D q) * (1 - ρ))) *
          Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) := by
    have hmul1 : (1 / Real.sqrt (D q)) * |∑ r, normalizedOp D E q r * y r| ≤
        (1 / Real.sqrt (D q)) *
          (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) *
            Real.sqrt (∑ r, D r * (b r - b0 r) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (one_div_pos.mpr hsDq).le
    have hmul2 :
        (1 / Real.sqrt (D q)) *
          (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) *
            Real.sqrt (∑ r, D r * (b r - b0 r) ^ 2)) ≤
        (1 / Real.sqrt (D q)) *
          (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) *
            (Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) / (1 - ρ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hsDq).le
      exact mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _)
    calc
      (1 / Real.sqrt (D q)) * |∑ r, normalizedOp D E q r * y r|
          ≤ (1 / Real.sqrt (D q)) *
              (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) *
                (Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) / (1 - ρ))) :=
        hmul1.trans hmul2
      _ = (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / (Real.sqrt (D q) * (1 - ρ))) *
            Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) := by
        field_simp [hsDq.ne', h1ρ.ne']
  linarith

/-- Explicit closed-form constant for the weighted diagonal bootstrap specialization. -/
def weightedDiagonalBootstrapConst (c C_0 C_E B_2 B_3 ρ : ℝ) : ℝ :=
  C_0 * (1 + c * C_E * B_2 * (1 + c * B_3 * C_E / (1 - ρ)))

/-- **Weighted Diagonal Bootstrap (sharp form).**
For any positive scale factor `c > 0`, positive weights `f, Q : ι → ℝ`, and diagonal
`D r = N / (c * Q r * f r)`, separates the leading term `C_0 * f q / L²` from the
off-diagonal bootstrap correction carrying `(Q q / √N) * (f q)² / L²`. -/
theorem weighted_diagonal_bootstrap_sharp
    (D : ι → ℝ) (E : ι → ι → ℝ) (b b0 f Q : ι → ℝ)
    {c N L C_E C_0 B_2 B_3 ρ : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hL : 0 < L)
    (hf : ∀ r, 0 < f r)
    (hQpos : ∀ r, 0 < Q r)
    (hD_eq : ∀ r, D r = N / (c * Q r * f r))
    (hsys : ∀ r, D r * b r + ∑ s, E r s * b s = D r * b0 r)
    (hM : ∀ x : ι → ℝ,
      ∑ r, (∑ s, normalizedOp D E r s * x s) ^ 2 ≤ ρ ^ 2 * ∑ s, (x s) ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ r s, |E r s| ≤ C_E * f r * f s)
    (hb0 : ∀ r, |b0 r| ≤ C_0 * f r / L ^ 2)
    (hB2 : ∑ r, (f r) ^ 2 ≤ B_2 * Real.sqrt N)
    (hB3 : ∑ r, Q r * (f r) ^ 3 ≤ B_3 * N)
    (q : ι) :
    |b q| ≤ C_0 * f q / L ^ 2 +
      (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) *
        (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hD : ∀ r, 0 < D r := fun r => by
    rw [hD_eq r]
    exact div_pos hN (mul_pos (mul_pos hc (hQpos r)) (hf r))
  have hCE : 0 ≤ C_E := by
    have h1 : 0 ≤ C_E * f q * f q := (abs_nonneg _).trans (hE q q)
    have h2 : 0 < f q * f q := mul_pos (hf q) (hf q)
    nlinarith
  have hC0 : 0 ≤ C_0 := by
    have h1 : 0 ≤ C_0 * f q / L ^ 2 := (abs_nonneg _).trans (hb0 q)
    have h2 : 0 < f q / L ^ 2 := div_pos (hf q) hL2
    have h3 : C_0 * f q / L ^ 2 = C_0 * (f q / L ^ 2) := by ring
    rw [h3] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  have hB2_nonneg : 0 ≤ B_2 := by
    have h1 : 0 ≤ B_2 * Real.sqrt N :=
      (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hB2
    exact nonneg_of_mul_nonneg_left h1 hsN
  have hB3_nonneg : 0 ≤ B_3 := by
    have h1 : 0 ≤ B_3 * N :=
      (Finset.sum_nonneg fun r _ => mul_nonneg (hQpos r).le (pow_nonneg (hf r).le 3)).trans hB3
    exact nonneg_of_mul_nonneg_left h1 hN
  have hEb0 : ∀ r, |∑ s, E r s * b0 s| ≤ C_E * C_0 * B_2 * Real.sqrt N * f r / L ^ 2 := by
    intro r
    calc
      |∑ s, E r s * b0 s| ≤ ∑ s, |E r s * b0 s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, |E r s| * |b0 s| := Finset.sum_congr rfl fun s _ => abs_mul _ _
      _ ≤ ∑ s, (C_E * f r * f s) * (C_0 * f s / L ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        exact mul_le_mul (hE r s) (hb0 s) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCE (hf r).le) (hf s).le)
      _ = (C_E * C_0 * f r / L ^ 2) * ∑ s, (f s) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      _ ≤ (C_E * C_0 * f r / L ^ 2) * (B_2 * Real.sqrt N) := by
        refine mul_le_mul_of_nonneg_left hB2 ?_
        exact div_nonneg (mul_nonneg (mul_nonneg hCE hC0) (hf r).le) hL2.le
      _ = C_E * C_0 * B_2 * Real.sqrt N * f r / L ^ 2 := by ring
  have hTb0_q : |firstIterate D E b0 q| ≤
      c * C_E * C_0 * B_2 * (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by
    unfold firstIterate
    rw [abs_div, abs_of_pos (hD q)]
    calc
      |∑ s, E q s * b0 s| / D q
          ≤ (C_E * C_0 * B_2 * Real.sqrt N * f q / L ^ 2) / D q :=
        div_le_div_of_nonneg_right (hEb0 q) (hD q).le
      _ = (C_E * C_0 * B_2 * Real.sqrt N * f q / L ^ 2) / (N / (c * Q q * f q)) := by
        rw [hD_eq q]
      _ = c * C_E * C_0 * B_2 * (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by
        have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
        field_simp [hc.ne', hN.ne', hsN.ne', hL2.ne', (hQpos q).ne', (hf q).ne']
        rw [hsqN]
  have hTb0_l2 :
      Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) ≤
        Real.sqrt (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) := by
    have hsum : ∑ r, D r * (firstIterate D E b0 r) ^ 2 ≤
        (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) ^ 2 := by
      calc
        ∑ r, D r * (firstIterate D E b0 r) ^ 2
            = ∑ r, (|∑ s, E r s * b0 s|) ^ 2 / D r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          unfold firstIterate
          rw [sq_abs]
          field_simp [(hD r).ne']
        _ ≤ ∑ r, (C_E * C_0 * B_2 * Real.sqrt N * f r / L ^ 2) ^ 2 / D r := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hEb0 r) 2) (hD r).le
        _ = (c * (C_E * C_0 * B_2) ^ 2 / L ^ 4) * ∑ r, Q r * (f r) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hD_eq r]
          have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
          field_simp [hc.ne', hN.ne', hL.ne', (hQpos r).ne', (hf r).ne']
          rw [hsqN]
        _ ≤ (c * (C_E * C_0 * B_2) ^ 2 / L ^ 4) * (B_3 * N) := by
          refine mul_le_mul_of_nonneg_left hB3 ?_
          exact div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (pow_nonneg hL.le 4)
        _ = (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) ^ 2 := by
          have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
          field_simp [hL.ne']
          rw [hsqN]
    have hcoeff_nonneg : 0 ≤ C_E * C_0 * B_2 * Real.sqrt N / L ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCE hC0) hB2_nonneg) hsN.le) hL2.le
    calc
      Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2)
          ≤ Real.sqrt ((c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (c * B_3) * Real.sqrt ((C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) ^ 2) :=
        Real.sqrt_mul (mul_nonneg hc.le hB3_nonneg) _
      _ = Real.sqrt (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2) := by
        rw [Real.sqrt_sq hcoeff_nonneg]
  have hM_row :
      Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / Real.sqrt (D q) ≤
        Real.sqrt (c * B_3) * (c * C_E * Q q * (f q) ^ 2 / N) := by
    have hErow : ∑ r, (E q r) ^ 2 / D r ≤ (c * B_3) * (C_E * f q) ^ 2 := by
      calc
        ∑ r, (E q r) ^ 2 / D r
            = ∑ r, (|E q r|) ^ 2 / D r := by
          refine Finset.sum_congr rfl fun r _ => by rw [sq_abs]
        _ ≤ ∑ r, (C_E * f q * f r) ^ 2 / D r := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hE q r) 2) (hD r).le
        _ = (c * C_E ^ 2 * (f q) ^ 2 / N) * ∑ r, Q r * (f r) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hD_eq r]
          field_simp [hc.ne', hN.ne', (hQpos r).ne', (hf r).ne']
        _ ≤ (c * C_E ^ 2 * (f q) ^ 2 / N) * (B_3 * N) := by
          refine mul_le_mul_of_nonneg_left hB3 ?_
          exact div_nonneg (mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)) hN.le
        _ = (c * B_3) * (C_E * f q) ^ 2 := by
          field_simp [hN.ne']
    have hMsum : ∑ r, (normalizedOp D E q r) ^ 2 = (1 / D q) * ∑ r, (E q r) ^ 2 / D r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold normalizedOp
      rw [div_pow, Real.sq_sqrt (mul_pos (hD q) (hD r)).le]
      ring
    have hsDq : 0 < Real.sqrt (D q) := Real.sqrt_pos.mpr (hD q)
    have hMdiv : Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / Real.sqrt (D q) =
        Real.sqrt (∑ r, (E q r) ^ 2 / D r) / D q := by
      rw [hMsum, Real.sqrt_mul (one_div_pos.mpr (hD q)).le, Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hsDq.ne', (hD q).ne']
      rw [Real.sq_sqrt (hD q).le]
      ring
    rw [hMdiv]
    calc
      Real.sqrt (∑ r, (E q r) ^ 2 / D r) / D q
          ≤ Real.sqrt ((c * B_3) * (C_E * f q) ^ 2) / D q :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hErow) (hD q).le
      _ = (Real.sqrt (c * B_3) * (C_E * f q)) / D q := by
        rw [Real.sqrt_mul (mul_nonneg hc.le hB3_nonneg),
          Real.sqrt_sq (mul_nonneg hCE (hf q).le)]
      _ = (Real.sqrt (c * B_3) * (C_E * f q)) / (N / (c * Q q * f q)) := by rw [hD_eq q]
      _ = Real.sqrt (c * B_3) * (c * C_E * Q q * (f q) ^ 2 / N) := by
        field_simp [hc.ne', hN.ne', (hQpos q).ne', (hf q).ne']
  have hboot := one_step_coordinate_bootstrap D E b b0 hD hsys hM hρ0 hρ1 q
  have hterm3 :
      (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / (Real.sqrt (D q) * (1 - ρ))) *
        Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) ≤
      (c ^ 2 * B_3 * C_E ^ 2 * C_0 * B_2 / (1 - ρ)) *
        (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by
    have hsplit :
        Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / (Real.sqrt (D q) * (1 - ρ)) =
          (Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / Real.sqrt (D q)) / (1 - ρ) :=
      div_mul_eq_div_div _ _ _
    rw [hsplit]
    have h1 :
        ((Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / Real.sqrt (D q)) / (1 - ρ)) *
          Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2) ≤
        ((Real.sqrt (c * B_3) * (c * C_E * Q q * (f q) ^ 2 / N)) / (1 - ρ)) *
          (Real.sqrt (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2)) := by
      refine mul_le_mul
        (div_le_div_of_nonneg_right hM_row h1ρ.le) hTb0_l2 (Real.sqrt_nonneg _) ?_
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc.le hCE) (hQpos q).le)
          (sq_nonneg _)) hN.le)) h1ρ.le
    calc
      ((Real.sqrt (∑ r, (normalizedOp D E q r) ^ 2) / Real.sqrt (D q)) / (1 - ρ)) *
          Real.sqrt (∑ r, D r * (firstIterate D E b0 r) ^ 2)
          ≤ ((Real.sqrt (c * B_3) * (c * C_E * Q q * (f q) ^ 2 / N)) / (1 - ρ)) *
              (Real.sqrt (c * B_3) * (C_E * C_0 * B_2 * Real.sqrt N / L ^ 2)) := h1
      _ = (c ^ 2 * B_3 * C_E ^ 2 * C_0 * B_2 / (1 - ρ)) *
            (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by
        have hsqB3 : (Real.sqrt (c * B_3)) ^ 2 = c * B_3 :=
          Real.sq_sqrt (mul_nonneg hc.le hB3_nonneg)
        have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
        field_simp [hN.ne', hsN.ne', hL2.ne', h1ρ.ne']
        rw [hsqB3, hsqN]
        ring
  have hcombine :
      C_0 * f q / L ^ 2 +
        c * C_E * C_0 * B_2 * (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 +
        (c ^ 2 * B_3 * C_E ^ 2 * C_0 * B_2 / (1 - ρ)) *
          (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 =
      C_0 * f q / L ^ 2 +
        (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) *
          (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 := by ring
  linarith [hb0 q]

/-- **Weighted Diagonal Bootstrap (uniform form).**
Under `1 ≤ f r` and `Q r ≤ √N`, every coordinate satisfies
`|b q| ≤ weightedDiagonalBootstrapConst c C_0 C_E B_2 B_3 ρ * (f q)² / L²`
with an explicit closed-form constant independent of `N, L, q`. -/
theorem weighted_diagonal_bootstrap
    (D : ι → ℝ) (E : ι → ι → ℝ) (b b0 f Q : ι → ℝ)
    {c N L C_E C_0 B_2 B_3 ρ : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hL : 0 < L)
    (hf1 : ∀ r, 1 ≤ f r)
    (hQpos : ∀ r, 0 < Q r) (hQle : ∀ r, Q r ≤ Real.sqrt N)
    (hD_eq : ∀ r, D r = N / (c * Q r * f r))
    (hsys : ∀ r, D r * b r + ∑ s, E r s * b s = D r * b0 r)
    (hM : ∀ x : ι → ℝ,
      ∑ r, (∑ s, normalizedOp D E r s * x s) ^ 2 ≤ ρ ^ 2 * ∑ s, (x s) ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ r s, |E r s| ≤ C_E * f r * f s)
    (hb0 : ∀ r, |b0 r| ≤ C_0 * f r / L ^ 2)
    (hB2 : ∑ r, (f r) ^ 2 ≤ B_2 * Real.sqrt N)
    (hB3 : ∑ r, Q r * (f r) ^ 3 ≤ B_3 * N)
    (q : ι) :
    |b q| ≤ weightedDiagonalBootstrapConst c C_0 C_E B_2 B_3 ρ * (f q) ^ 2 / L ^ 2 := by
  have hf : ∀ r, 0 < f r := fun r => lt_of_lt_of_le zero_lt_one (hf1 r)
  have hsharp := weighted_diagonal_bootstrap_sharp D E b b0 f Q hc hN hL hf hQpos hD_eq
    hsys hM hρ0 hρ1 hE hb0 hB2 hB3 q
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hCE : 0 ≤ C_E := by
    have h1 : 0 ≤ C_E * f q * f q := (abs_nonneg _).trans (hE q q)
    have h2 : 0 < f q * f q := mul_pos (hf q) (hf q)
    nlinarith
  have hC0 : 0 ≤ C_0 := by
    have h1 : 0 ≤ C_0 * f q / L ^ 2 := (abs_nonneg _).trans (hb0 q)
    have h2 : 0 < f q / L ^ 2 := div_pos (hf q) hL2
    have h3 : C_0 * f q / L ^ 2 = C_0 * (f q / L ^ 2) := by ring
    rw [h3] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  have hB2_nonneg : 0 ≤ B_2 := by
    have h1 : 0 ≤ B_2 * Real.sqrt N :=
      (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hB2
    exact nonneg_of_mul_nonneg_left h1 hsN
  have hB3_nonneg : 0 ≤ B_3 := by
    have h1 : 0 ≤ B_3 * N :=
      (Finset.sum_nonneg fun r _ => mul_nonneg (hQpos r).le (pow_nonneg (hf r).le 3)).trans hB3
    exact nonneg_of_mul_nonneg_left h1 hN
  have hfq_le_sq : f q ≤ (f q) ^ 2 := by
    nlinarith [hf1 q]
  have hQ_ratio : Q q / Real.sqrt N ≤ 1 := (div_le_one hsN).mpr (hQle q)
  have hterm1 : C_0 * f q / L ^ 2 ≤ C_0 * (f q) ^ 2 / L ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfq_le_sq hC0) hL2.le
  have hfac_nonneg : 0 ≤ c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ)) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc.le hCE) hC0) hB2_nonneg) ?_
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (mul_nonneg hc.le hB3_nonneg) hCE) h1ρ.le)
  have hterm2 :
      (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) *
        (Q q / Real.sqrt N) * (f q) ^ 2 / L ^ 2 ≤
      (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) * (f q) ^ 2 / L ^ 2 := by
    have hm :
        (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) * (Q q / Real.sqrt N) ≤
        (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) := by
      simpa using mul_le_mul_of_nonneg_left hQ_ratio hfac_nonneg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hL2.le
  have hsum_eq :
      C_0 * (f q) ^ 2 / L ^ 2 +
        (c * C_E * C_0 * B_2 * (1 + c * B_3 * C_E / (1 - ρ))) * (f q) ^ 2 / L ^ 2 =
      weightedDiagonalBootstrapConst c C_0 C_E B_2 B_3 ρ * (f q) ^ 2 / L ^ 2 := by
    unfold weightedDiagonalBootstrapConst
    ring
  linarith

end OneStepNeumannBootstrap

section TiltedCauchyExponent

/-- The tilted-Cauchy objective `φ(z) = z + 1 / (2 * z) - 3 / 2`. -/
def tiltExponent (z : ℝ) : ℝ :=
  z + 1 / (2 * z) - 3 / 2

/-- Exact square-completion identity for `tiltExponent`. -/
lemma tiltExponent_sub_min {z : ℝ} (hz : 0 < z) :
    tiltExponent z - (Real.sqrt 2 - 3 / 2) = (z - 1 / Real.sqrt 2) ^ 2 / z := by
  unfold tiltExponent
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube2 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq2]
  field_simp [hz.ne', hs2.ne']
  ring_nf
  simp only [hsq2, hcube2]
  ring

/-- **Tilted-Cauchy Exponent Inequality:**
For all `z > 0`, `z + 1 / (2 * z) - 3 / 2 ≥ √2 - 3 / 2`. -/
theorem tiltExponent_ge_sqrt_two_sub {z : ℝ} (hz : 0 < z) :
    tiltExponent z ≥ Real.sqrt 2 - 3 / 2 := by
  have h := tiltExponent_sub_min hz
  have hnn : 0 ≤ (z - 1 / Real.sqrt 2) ^ 2 / z := div_nonneg (sq_nonneg _) hz.le
  linarith

/-- Equality holds at the optimal tilt `z = 1 / √2`. -/
theorem tiltExponent_eq_at_inv_sqrt_two :
    tiltExponent (1 / Real.sqrt 2) = Real.sqrt 2 - 3 / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h := tiltExponent_sub_min (one_div_pos.mpr hs2)
  rw [sub_self, zero_pow (by norm_num), zero_div] at h
  linarith

/-- Equality characterization: for `z > 0`, `tiltExponent z = √2 - 3 / 2 ↔ z = 1 / √2`. -/
theorem tiltExponent_eq_iff {z : ℝ} (hz : 0 < z) :
    tiltExponent z = Real.sqrt 2 - 3 / 2 ↔ z = 1 / Real.sqrt 2 := by
  constructor
  · intro heq
    have h := tiltExponent_sub_min hz
    have h0 : (z - 1 / Real.sqrt 2) ^ 2 / z = 0 := by linarith
    have hsq0 : (z - 1 / Real.sqrt 2) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hz.ne'
    have hsub0 : z - 1 / Real.sqrt 2 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · intro hz_eq
    rw [hz_eq]
    exact tiltExponent_eq_at_inv_sqrt_two

/-- Rational witness `z = 7 / 10`: `tiltExponent (7 / 10) = -3 / 35`. -/
theorem tiltExponent_seven_tenths :
    tiltExponent (7 / 10) = -(3 / 35) := by
  unfold tiltExponent
  norm_num

/-- Strict rational bound at `z = 7 / 10`: `tiltExponent (7 / 10) < -857 / 10000`. -/
theorem tiltExponent_seven_tenths_lt :
    tiltExponent (7 / 10) < -(857 / 10000) := by
  rw [tiltExponent_seven_tenths]
  norm_num

/-- Rational witness `z = 3 / 4`: `tiltExponent (3 / 4) = -1 / 12`. -/
theorem tiltExponent_three_fourths :
    tiltExponent (3 / 4) = -(1 / 12) := by
  unfold tiltExponent
  norm_num

/-- Certified numerical enclosure for the optimal exponent:
`-858 / 10000 < √2 - 3 / 2 < -857 / 10000`. -/
theorem optimal_tiltExponent_bounds :
    -(858 / 10000 : ℝ) < Real.sqrt 2 - 3 / 2 ∧ Real.sqrt 2 - 3 / 2 < -(857 / 10000 : ℝ) := by
  constructor
  · have h1 : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have h2 : Real.sqrt 2 - 3 / 2 ≤ tiltExponent (7 / 10) :=
      tiltExponent_ge_sqrt_two_sub (by norm_num)
    exact lt_of_le_of_lt h2 tiltExponent_seven_tenths_lt

end TiltedCauchyExponent

end GoldbachCircleToolkit.NeumannBootstrap
