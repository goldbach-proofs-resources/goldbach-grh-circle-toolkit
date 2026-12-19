/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia

Adapted from the Mellin–Barnes second-segment development (`scratch/mb2/MB2.lean`,
namespace `MB2`, Apache-2.0): moved into namespace
`GoldbachCircleToolkit.GammaVerticalModulus`, replaced the subset of Mathlib
imports by a single `Mathlib` import, and dropped the definitions and bounds
that depend on the Mellin–Barnes integrand/majorant.
-/
import Mathlib

/-!
# GammaVerticalModulusKit

Exact modulus identities for the Gamma function on vertical lines, together
with the elementary hyperbolic estimates used to bound them.

* `norm_Gamma_I_sq` : `‖Γ(i w)‖² = π / (w sinh(π w))` for `w ≠ 0`
* `norm_Gamma_one_sub_I_sq` : `‖Γ(1 - i t)‖² = π |t| / sinh(π |t|)`
* `norm_Gamma_half_add_I_sq` : `‖Γ(1/2 + i z)‖² = π / cosh(π z)`
* `norm_Gamma_neg_half_add_I_sq` : `‖Γ(-1/2 + i z)‖² = π / ((1/4 + z²) cosh(π z))`

Hyperbolic and square-root estimates:

* `sinh_le_exp_div_two`, `cosh_ge_exp_abs_div_two`, `inv_cosh_le`
* `mul_sinh_pi_eq_abs` : `w sinh(π w) = |w| sinh(π |w|)`
* `sqrt_abs_div_sinh_le` : `√(|t| / sinh(π |t|)) ≤ √2 √(1 + |t|) exp(-π |t| / 2)`
* `sqrt_abs_mul_sinh_le` : `√(|w| sinh(π |w|)) ≤ √|w| exp(π |w| / 2)`

Piecewise values of the exponential phase
`φ(r, t) = |2r + t|/2 - |t|/2 - |r + t|`:

* `phi_nonpos`, `phi_eq_pos`, `phi_eq_mid`, `phi_eq_left`, `phi_eq_far_left`.

Pure Mathlib.
-/

open Real Complex
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.GammaVerticalModulus

noncomputable section

/-- Elementary hyperbolic estimate: `sinh x ≤ exp x / 2` for `x ≥ 0`. -/
lemma sinh_le_exp_div_two {x : ℝ} (_hx : 0 ≤ x) :
    Real.sinh x ≤ Real.exp x / 2 := by
  rw [Real.sinh_eq]
  have h := Real.exp_pos (-x)
  linarith

/-- Elementary hyperbolic estimate: `exp |x| / 2 ≤ cosh x`. -/
lemma cosh_ge_exp_abs_div_two (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x := by
  have hcosh_abs : Real.cosh x = Real.cosh |x| := by
    cases le_total 0 x with
    | inl hx => rw [abs_of_nonneg hx]
    | inr hx => rw [abs_of_nonpos hx, Real.cosh_neg]
  rw [hcosh_abs, Real.cosh_eq]
  have hpos := Real.exp_pos (-|x|)
  linarith

/-- `1 / cosh x ≤ 2 exp(-|x|)`. -/
lemma inv_cosh_le (x : ℝ) : 1 / Real.cosh x ≤ 2 * Real.exp (-|x|) := by
  have hcpos : 0 < Real.cosh x := Real.cosh_pos x
  have h := cosh_ge_exp_abs_div_two x
  have hmul : 1 ≤ (2 * Real.exp (-|x|)) * Real.cosh x := by
    have h1 : 2 * Real.exp (-|x|) * (Real.exp |x| / 2) ≤
        2 * Real.exp (-|x|) * Real.cosh x :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : 2 * Real.exp (-|x|) * (Real.exp |x| / 2) = 1 := by
      have : 2 * Real.exp (-|x|) * (Real.exp |x| / 2) =
          Real.exp (-|x|) * Real.exp |x| := by ring
      rw [this, ← Real.exp_add]
      simp
    linarith
  rw [div_le_iff₀ hcpos]
  simpa [mul_assoc] using hmul

/-- `w sinh(π w) = |w| sinh(π |w|)` (both sides have the same sign). -/
lemma mul_sinh_pi_eq_abs (w : ℝ) :
    w * Real.sinh (Real.pi * w) = |w| * Real.sinh (Real.pi * |w|) := by
  cases le_total 0 w with
  | inl h => rw [abs_of_nonneg h]
  | inr h =>
    have hsin : Real.sinh (Real.pi * w) = -Real.sinh (Real.pi * (-w)) := by
      rw [show Real.pi * w = -(Real.pi * (-w)) by ring, Real.sinh_neg]
    rw [abs_of_nonpos h, hsin]
    ring

/-- `|Γ(iw)|² = π / (w sinh(πw))` (reflection formula and recurrence). -/
theorem norm_Gamma_I_sq (w : ℝ) (hw : w ≠ 0) :
    ‖Complex.Gamma ((w : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (w * Real.sinh (Real.pi * w)) := by
  set z : ℂ := (w : ℂ) * Complex.I with hz
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
  have hsin : Complex.sin ((Real.pi : ℂ) * z) =
      (((Real.sinh (Real.pi * w)) : ℝ) : ℂ) * Complex.I := by
    rw [hz]
    have h1 : (Real.pi : ℂ) * ((w : ℂ) * Complex.I) =
        ((Real.pi * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hc : conj z = -z := by
    rw [hz]
    apply Complex.ext <;> simp
  have hconj : Complex.Gamma (-z) = conj (Complex.Gamma z) := by
    rw [← Complex.Gamma_conj, hc]
  have hneg0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hG1 : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
    rw [show (1 : ℂ) - z = -z + 1 by ring, Complex.Gamma_add_one (-z) hneg0]
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [hsin, hG1, hconj] at href
  have hnorm := congrArg (fun u : ℂ => ‖u‖) href
  have hL : ‖Complex.Gamma z * ((-z) * conj (Complex.Gamma z))‖ =
      ‖z‖ * ‖Complex.Gamma z‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj]
    ring
  have hR : ‖(Real.pi : ℂ) /
      (((((Real.sinh (Real.pi * w)) : ℝ) : ℂ)) * Complex.I)‖ =
      Real.pi / |Real.sinh (Real.pi * w)| := by
    rw [norm_div, norm_mul]
    have hden : ‖((((Real.sinh (Real.pi * w)) : ℝ) : ℂ))‖ =
        |Real.sinh (Real.pi * w)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [Complex.norm_I, mul_one, hden, hnum]
  rw [hL, hR] at hnorm
  have hznorm : ‖z‖ = |w| := by
    rw [hz, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hznorm, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos] at hnorm
  have hS : Real.sinh (Real.pi * |w|) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hw))
  have hwabs : |w| ≠ 0 := abs_ne_zero.mpr hw
  have hden : |w| * Real.sinh (Real.pi * |w|) ≠ 0 := mul_ne_zero hwabs hS
  have hsq : ‖Complex.Gamma z‖ ^ 2 =
      Real.pi / (|w| * Real.sinh (Real.pi * |w|)) := by
    rw [eq_div_iff_mul_eq hden]
    calc ‖Complex.Gamma z‖ ^ 2 * (|w| * Real.sinh (Real.pi * |w|))
        = (|w| * ‖Complex.Gamma z‖ ^ 2) * Real.sinh (Real.pi * |w|) := by ring
      _ = (Real.pi / Real.sinh (Real.pi * |w|)) * Real.sinh (Real.pi * |w|) := by rw [hnorm]
      _ = Real.pi := by field_simp [hS]
  rw [hsq, ← mul_sinh_pi_eq_abs w]

/-- `|Γ(1-it)|² = π |t| / sinh(π|t|)`. -/
theorem norm_Gamma_one_sub_I_sq (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * |t| / Real.sinh (Real.pi * |t|) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hs : (-(t : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr ht0) Complex.I_ne_zero
  have hadd : 1 - (t : ℂ) * Complex.I = (-(t : ℂ) * Complex.I) + 1 := by ring
  rw [hadd, Complex.Gamma_add_one _ hs, norm_mul, mul_pow]
  have hn1 : ‖-(t : ℂ) * Complex.I‖ ^ 2 = |t| ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hG : ‖Complex.Gamma (-(t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (|t| * Real.sinh (Real.pi * |t|)) := by
    have harg : (-(t : ℂ) * Complex.I) = (((-t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, norm_Gamma_I_sq (-t) (neg_ne_zero.mpr ht), mul_sinh_pi_eq_abs (-t)]
    simp only [abs_neg]
  rw [hn1, hG]
  have hS : Real.sinh (Real.pi * |t|) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr ht))
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  field_simp [habs, hS]

/-- `|Γ(1/2+iz)|² = π / cosh(πz)` (reflection formula). -/
theorem norm_Gamma_half_add_I_sq (z : ℝ) :
    ‖Complex.Gamma ((1 : ℂ) / 2 + (z : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * z) := by
  set w : ℂ := (1 : ℂ) / 2 + (z : ℂ) * Complex.I with hw
  have hconjw : (1 : ℂ) - w = conj w := by
    apply Complex.ext
    · simp [hw]; norm_num
    · simp [hw]
  have href := Complex.Gamma_mul_Gamma_one_sub w
  rw [hconjw, Complex.Gamma_conj] at href
  have hsin : Complex.sin ((Real.pi : ℂ) * w) = (Real.cosh (Real.pi * z) : ℂ) := by
    rw [hw]
    have harg : (Real.pi : ℂ) * ((1 : ℂ) / 2 + (z : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.sin_add_mul_I]
    simp
  have hmain : Complex.Gamma w * conj (Complex.Gamma w) =
      ((Real.pi / Real.cosh (Real.pi * z) : ℝ) : ℂ) := by
    rw [href, hsin]
    push_cast
    field_simp [Real.cosh_pos (Real.pi * z) |>.ne']
  rw [Complex.mul_conj'] at hmain
  exact_mod_cast hmain

/-- `|Γ(-1/2+iz)|² = π / ((1/4+z²) cosh(πz))`
(recurrence `Γ(-1/2+iz) = Γ(1/2+iz)/(-1/2+iz)`). -/
theorem norm_Gamma_neg_half_add_I_sq (z : ℝ) :
    ‖Complex.Gamma (-(1 : ℂ) / 2 + (z : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / ((1 / 4 + z ^ 2) * Real.cosh (Real.pi * z)) := by
  set s : ℂ := -(1 : ℂ) / 2 + (z : ℂ) * Complex.I with hsdef
  have hs0 : s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hsdef] at hre
    simp at hre
  have hsp1 : s + 1 = (1 : ℂ) / 2 + (z : ℂ) * Complex.I := by
    rw [hsdef]; ring
  have hEq : Complex.Gamma s =
      Complex.Gamma ((1 : ℂ) / 2 + (z : ℂ) * Complex.I) / s := by
    have h := Complex.Gamma_add_one s hs0
    rw [hsp1] at h
    rw [eq_div_iff_mul_eq hs0, mul_comm]
    exact h.symm
  rw [hEq, norm_div, div_pow, norm_Gamma_half_add_I_sq z]
  have hsnormsq : ‖s‖ ^ 2 = 1 / 4 + z ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsdef]
    simp
    ring
  rw [hsnormsq]
  have hzpos : 0 < 1 / 4 + z ^ 2 := by positivity
  have hcpos : 0 < Real.cosh (Real.pi * z) := Real.cosh_pos _
  field_simp [hzpos.ne', hcpos.ne']

/-- Ratio estimate: `sqrt(|t|/sinh(π|t|)) ≤ sqrt2 sqrt(1+|t|) exp(-π|t|/2)`. -/
lemma sqrt_abs_div_sinh_le (t : ℝ) :
    Real.sqrt (|t| / Real.sinh (Real.pi * |t|)) ≤
      Real.sqrt 2 * Real.sqrt (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) := by
  by_cases ht : t = 0
  · subst t
    simp
  · have habs : 0 < |t| := abs_pos.mpr ht
    set x : ℝ := Real.pi * |t| with hx
    have hxpos : 0 < x := mul_pos Real.pi_pos habs
    have hExp : 1 + 2 * x ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x)
      linarith
    have hdenom : 0 < 1 + 2 * x := by positivity
    have hinv : Real.exp (-(2 * x)) ≤ 1 / (1 + 2 * x) := by
      rw [Real.exp_neg]
      simpa [one_div] using one_div_le_one_div_of_le hdenom hExp
    have hnegx : Real.exp (-x) ≤ Real.exp x / (1 + 2 * x) := by
      have hrec : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrec]
      have := mul_le_mul_of_nonneg_left hinv (Real.exp_pos x).le
      have hrew : Real.exp x * (1 / (1 + 2 * x)) = Real.exp x / (1 + 2 * x) := by
        field_simp
      rwa [hrew] at this
    have hsinh_lower : Real.exp x * x / (1 + 2 * x) ≤ Real.sinh x := by
      rw [Real.sinh_eq]
      have hmid : Real.exp x * x / (1 + 2 * x) =
          (Real.exp x - Real.exp x / (1 + 2 * x)) / 2 := by
        field_simp [hdenom.ne']
        ring
      rw [hmid]
      linarith
    have hdenpos : 0 < Real.exp x * x / (1 + 2 * x) := by positivity
    have hnum : 0 ≤ x / Real.pi := by positivity
    have hle_div : (x / Real.pi) / Real.sinh x ≤
        (x / Real.pi) / (Real.exp x * x / (1 + 2 * x)) :=
      div_le_div_of_nonneg_left hnum hdenpos hsinh_lower
    have ht_eq : |t| = x / Real.pi := by
      rw [hx]
      field_simp [Real.pi_pos.ne']
    have hA1 : |t| / Real.sinh x ≤ (x / Real.pi) / (Real.exp x * x / (1 + 2 * x)) := by
      rw [ht_eq]
      exact hle_div
    have hRHS : (x / Real.pi) / (Real.exp x * x / (1 + 2 * x)) =
        (1 + 2 * x) / Real.pi * Real.exp (-x) := by
      rw [Real.exp_neg]
      field_simp [hxpos.ne', (Real.exp_pos x).ne', Real.pi_pos.ne']
    have hcoef : (1 + 2 * x) / Real.pi ≤ 2 * (1 + |t|) := by
      rw [hx]
      field_simp [Real.pi_pos.ne']
      nlinarith [Real.pi_gt_three]
    have hA2 : |t| / Real.sinh x ≤ 2 * (1 + |t|) * Real.exp (-x) := by
      calc |t| / Real.sinh x
          ≤ (1 + 2 * x) / Real.pi * Real.exp (-x) := hA1.trans_eq hRHS
        _ ≤ 2 * (1 + |t|) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (-x)).le
    set B : ℝ := Real.sqrt 2 * Real.sqrt (1 + |t|) * Real.exp (-(x / 2)) with hB
    have hB_nonneg : 0 ≤ B := by positivity
    have hB_sq : B ^ 2 = 2 * (1 + |t|) * Real.exp (-x) := by
      rw [hB, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      have hexp2 : (Real.exp (-(x / 2))) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hexp2]
    have hle_sq : |t| / Real.sinh x ≤ B ^ 2 := by
      rw [hB_sq]
      exact hA2
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_sq hB_nonneg] at hsqrt
    simpa [hB, hx] using hsqrt

/-- Numerator estimate:
`sqrt(|w| sinh(π|w|)) ≤ sqrt|w| exp(π|w|/2)`. -/
lemma sqrt_abs_mul_sinh_le (w : ℝ) :
    Real.sqrt (|w| * Real.sinh (Real.pi * |w|)) ≤
      Real.sqrt |w| * Real.exp (Real.pi * |w| / 2) := by
  have hx : 0 ≤ Real.pi * |w| := by positivity
  have hsinh : Real.sinh (Real.pi * |w|) ≤ Real.exp (Real.pi * |w|) := by
    have h1 := sinh_le_exp_div_two hx
    have h2 : 0 < Real.exp (Real.pi * |w|) := Real.exp_pos _
    linarith
  have hprod : |w| * Real.sinh (Real.pi * |w|) ≤ |w| * Real.exp (Real.pi * |w|) :=
    mul_le_mul_of_nonneg_left hsinh (abs_nonneg w)
  have hBnonneg : 0 ≤ Real.sqrt |w| * Real.exp (Real.pi * |w| / 2) := by positivity
  have hsq : (Real.sqrt |w| * Real.exp (Real.pi * |w| / 2)) ^ 2 =
      |w| * Real.exp (Real.pi * |w|) := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg w)]
    have hexp : (Real.exp (Real.pi * |w| / 2)) ^ 2 = Real.exp (Real.pi * |w|) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
  calc Real.sqrt (|w| * Real.sinh (Real.pi * |w|))
      ≤ Real.sqrt ((Real.sqrt |w| * Real.exp (Real.pi * |w| / 2)) ^ 2) := by
        rw [hsq]
        exact Real.sqrt_le_sqrt hprod
    _ = Real.sqrt |w| * Real.exp (Real.pi * |w| / 2) := Real.sqrt_sq hBnonneg

/-- The exponential phase `φ(r,t) = |2r+t|/2 − |t|/2 − |r+t|` is nonpositive
(triangle inequality). -/
lemma phi_nonpos (r t : ℝ) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| ≤ 0 := by
  have h1 : |2 * r + t| = 2 * |r + t / 2| := by
    rw [show 2 * r + t = 2 * (r + t / 2) by ring, abs_mul]
    norm_num
  have htri : |r + t / 2| ≤ |r + t| + |t| / 2 := by
    have h := abs_add_le (r + t) (-(t / 2))
    have hrew : r + t + -(t / 2) = r + t / 2 := by ring
    have hneg : |-(t / 2)| = |t| / 2 := by
      rw [abs_neg, abs_div, abs_two]
    rw [hrew, hneg] at h
    exact h
  rw [h1]
  linarith

/-- The value on `t > 0` (and `r ≥ 0`): `φ = −t`. -/
lemma phi_eq_pos {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| = -t := by
  have h1 : 0 ≤ 2 * r + t := by linarith
  have h2 : 0 ≤ r + t := by linarith
  rw [abs_of_nonneg h1, abs_of_pos ht, abs_of_nonneg h2]
  ring

/-- The value on `−r < t < 0`: `φ = 0`. -/
lemma phi_eq_mid {r t : ℝ} (ht0 : t < 0) (ht1 : -r < t) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| = 0 := by
  have h1 : 0 ≤ 2 * r + t := by linarith
  have h2 : 0 ≤ r + t := by linarith
  rw [abs_of_nonneg h1, abs_of_nonpos ht0.le, abs_of_nonneg h2]
  ring

/-- The value on `−2r < t < −r`: `φ = 2r + 2t`. -/
lemma phi_eq_left {r t : ℝ} (ht0 : t < -r) (ht1 : -2 * r < t) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| = 2 * r + 2 * t := by
  have h1 : 0 ≤ 2 * r + t := by linarith
  have h2 : t ≤ 0 := by linarith
  have h3 : r + t ≤ 0 := by linarith
  rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonpos h3]
  ring

/-- The value on `t < −2r`: `φ = t`. -/
lemma phi_eq_far_left {r t : ℝ} (hr : 0 < r) (ht : t < -2 * r) :
    |2 * r + t| / 2 - |t| / 2 - |r + t| = t := by
  have h1 : 2 * r + t ≤ 0 := by linarith
  have h2 : t ≤ 0 := by linarith
  have h3 : r + t ≤ 0 := by linarith
  rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3]
  ring

end

end GoldbachCircleToolkit.GammaVerticalModulus
