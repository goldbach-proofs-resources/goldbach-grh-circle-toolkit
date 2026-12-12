/-
Copyright (c) 2026 AaronZhu-dev.
Released under Apache 2.0 license as described in the file LICENSE.
Author: AaronZhu-dev.
-/
import Mathlib

/-!
# Complex Gaussian polynomial moments

Integrability for every natural-order moment of `exp (-x² + z*x)`, its integration-
by-parts recurrence, and an explicit cubic moment. The parameter `z` is arbitrary
complex, so the same formula also evaluates polynomial Gaussian Fourier transforms.

Adapted and extracted from AaronZhu-dev's accepted proof in
`CGandGameEngineLearner/goldbach-proofs`, commit
`8bbdc349625266369240ad0bb3e9316d6b7b6516`, module
`Conjectures.SieveParity.BesselKuznetsovTransformDecay` (Apache-2.0).
Only the general Gaussian calculations are extracted here.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace GoldbachCircleToolkit.GaussianCubicMoments

/-- A complex Gaussian with an arbitrary complex linear term. -/
noncomputable def gaussian (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ)^2 + z*x)

/-- Every natural-order polynomial moment is absolutely integrable. -/
lemma integrable_moment (z : ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ)^n * gaussian z x) := by
  have hg : Integrable (fun x : ℝ => x^n * Real.exp (-(1/2 : ℝ)*x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))
        (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine (hg.norm.const_mul (Real.exp (z.re^2/2))).mono' (by fun_prop [gaussian]) ?_
  filter_upwards with x
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), gaussian, Complex.norm_exp]
  have he : (-(x : ℂ)^2 + z*x).re = -x^2 + z.re*x := by
    simp only [Complex.add_re, Complex.neg_re, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [he]
  calc
    |x|^n * Real.exp (-x^2 + z.re*x) ≤
        |x|^n * Real.exp (z.re^2/2 -(1/2 : ℝ)*x^2) := by
      gcongr
      nlinarith [sq_nonneg (x-z.re)]
    _ = Real.exp (z.re^2/2) * (|x|^n * Real.exp (-(1/2 : ℝ)*x^2)) := by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      ring

/-- The real-variable derivative of the complex Gaussian. -/
lemma gaussian_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (gaussian z) ((z-2*x)*gaussian z x) x := by
  have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    exact_mod_cast (hasDerivAt_id x).ofReal_comp
  have h := ((hc.pow 2).neg.add (hc.const_mul z)).cexp
  convert! h using 1
  simp only [gaussian, Pi.pow_apply, Pi.add_apply,
    Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Integration by parts gives the Gaussian moment recurrence, including order zero. -/
lemma moment_recurrence (z : ℂ) (n : ℕ) :
    2 * (∫ x : ℝ, (x : ℂ)^(n+1) * gaussian z x) =
      z * (∫ x : ℝ, (x : ℂ)^n * gaussian z x) +
      n * (∫ x : ℝ, (x : ℂ)^(n-1) * gaussian z x) := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)^n)
      ((n : ℂ)*(x : ℂ)^(n-1)) x := by
    intro x
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      exact_mod_cast (hasDerivAt_id x).ofReal_comp
    simpa using! hc.pow n
  have h0 := integrable_moment z n
  have h1 := integrable_moment z (n+1)
  have hm := integrable_moment z (n-1)
  have hleft : Integrable (fun x : ℝ => (x : ℂ)^n * ((z-2*x)*gaussian z x)) := by
    convert (h0.const_mul z).sub (h1.const_mul 2) using 1
    ext x
    simp only [Pi.sub_apply, pow_succ]
    ring
  have hright : Integrable (fun x : ℝ => ((n : ℂ)*(x : ℂ)^(n-1))*gaussian z x) := by
    convert hm.const_mul (n : ℂ) using 1
    ext x
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (x : ℂ)^n) (v := gaussian z)
    (u' := fun x : ℝ => (n : ℂ)*(x : ℂ)^(n-1))
    (v' := fun x : ℝ => (z-2*x)*gaussian z x)
    (fun x _ => hp x) (fun x _ => gaussian_deriv z x) hleft hright h0
  have hL : (∫ x : ℝ, (x : ℂ)^n * ((z-2*x)*gaussian z x)) =
      z * (∫ x : ℝ, (x : ℂ)^n * gaussian z x) -
      2 * (∫ x : ℝ, (x : ℂ)^(n+1) * gaussian z x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
      (h0.const_mul z) (h1.const_mul 2)]
    congr 1
    ext x
    simp only [pow_succ]
    ring
  have hR : (∫ x : ℝ, ((n : ℂ)*(x : ℂ)^(n-1))*gaussian z x) =
      n * (∫ x : ℝ, (x : ℂ)^(n-1) * gaussian z x) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hL, hR] at h
  linear_combination -h

set_option maxHeartbeats 1600000 in
/-- Exact cubic-plus-quarter moment for arbitrary complex linear parameter. -/
theorem moment_three_plus_quarter (z : ℂ) :
    (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * gaussian z x) =
      ((z^3+7*z)/8) * ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (z^2/4)) := by
  have h0 : (∫ x : ℝ, gaussian z x) =
      (Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (z^2/4) := by
    simpa [gaussian, div_neg] using integral_cexp_quadratic (b := (-1 : ℂ))
      (by norm_num : (-1 : ℂ).re < 0) z 0
  have h1 := moment_recurrence z 0
  have h2 := moment_recurrence z 1
  have h3 := moment_recurrence z 2
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one] at h1 h2 h3
  have hi : (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * gaussian z x) =
      (∫ x : ℝ, (x : ℂ)^3 * gaussian z x) +
        (∫ x : ℝ, (x : ℂ)^1 * gaussian z x)/4 := by
    rw [← integral_div, ← integral_add (integrable_moment z 3)
      ((integrable_moment z 1).div_const 4)]
    congr 1
    ext x
    simp only [pow_one]
    ring
  rw [hi]
  simp only [pow_one]
  linear_combination h3/2 + z*h2/4 + (z^2/8+5/8)*h1 +
    ((z^3+7*z)/8)*h0

end GoldbachCircleToolkit.GaussianCubicMoments
