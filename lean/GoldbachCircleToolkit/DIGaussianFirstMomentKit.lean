import Mathlib

/-!
# The Gaussian first moment quoted on DI p. 260

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.

Printed p. 260, in the passage that derives the estimates (5.6) and (5.7) for the
kernel `Φ`, reads:

  Moreover we have (see [G-R], p. 214)

  `∫_{-∞}^{∞} t e^{-(t/K)²} sin(2tξ) dt = √π K³ ξ e^{-(ξK)²}`.

The formula is therefore quoted by Deshouillers--Iwaniec from Gradshteyn--Ryzhik;
it is not a statement that they prove, and this module formalises exactly that
formula together with the general Gaussian first moment of which it is an
instance.  Gradshteyn--Ryzhik p. 214 itself was not consulted here: the reference
to [G-R] is Deshouillers--Iwaniec's own.

## What is printed and what is this module's own hypothesis

* The printed line carries no positivity assumption on `K`.  The hypothesis
  `0 < K` is this module's own, and it cannot be dropped: `(t/K)²` is undefined
  in the printed formula at `K = 0`, and for `K ≠ 0` the left-hand side
  `∫ t, t e^{-(t/K)²} sin(2tξ)` is even in `K` while the right-hand side
  `√π K³ ξ e^{-(ξK)²}` is odd in `K`.  It is also what turns `√(π K²)` into
  `√π K`.
* The printed line writes `e^{-(t/K)²}` and `e^{-(ξK)²}`.  The general theorem
  below is stated with `e^{-a t²}` and `e^{-ω²/(4a)}`, and the printed form is
  the instance `a = 1/K²`, `ω = 2ξ`.

## What this file does not contain

Nothing here proves (5.6), (5.7) or the hybrid large sieve (5.5).  The printed
derivation of (5.6) also needs the contour integral `∫_{-i}^{i} K_{2it}(xv) dv/v`
of the modified Bessel function of imaginary order, which this module does not
touch.

## Declarations

| Lean declaration | paper |
| :--- | :--- |
| `integral_mul_exp_neg_mul_sq_mul_sin` | the Gaussian first moment in the general variables `a`, `ω` |
| `integral_mul_exp_neg_sq_div_mul_sin` | the printed line, with `a = 1/K²` and `ω = 2ξ` |
-/

public section

open MeasureTheory Filter Set

open scoped Topology

namespace GoldbachCircleToolkit

namespace DIGaussianFirstMoment

/-- The integrand `e^{-a x²} cos(ω x)` is integrable. -/
private theorem integrable_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos (ω * x)) := by
  refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- The real part of the Gaussian Fourier integral: for `0 < a`,
`∫ x, e^{-a x²} cos(ω x) = √(π/a) e^{-ω²/(4a)}`.  This is the zeroth moment, whose
derivative in `ω` is the first moment proved below. -/
private theorem integral_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (ω * x) =
      Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := by
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) ?_
    filter_upwards [] with x
    have hnorm : ‖Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)‖ = Real.exp (-a * x ^ 2) := by
      rw [norm_mul,
        show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul, norm_cexp_neg_mul_sq, Complex.ofReal_re]
    rw [hnorm]
  have hgauss := fourierIntegral_gaussian (b := (a : ℂ)) (by exact_mod_cast ha) (ω : ℂ)
  have hre : (∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re) =
      (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint
  have hlhs : (fun x : ℝ => (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re) =
      fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos (ω * x) := by
    funext x
    have hre1 : (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))).re = Real.cos (ω * x) := by
      rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_ofReal_mul_I_re (ω * x)
    have him1 : (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))).im = Real.sin (ω * x) := by
      rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_ofReal_mul_I_im (ω * x)
    have h2 : Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
      rw [show -(a : ℂ) * (x : ℂ) ^ 2 = ((-a * x ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact (Complex.ofReal_exp (-a * x ^ 2)).symm
    rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre1, him1]
    ring
  have hrhs : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(ω : ℂ) ^ 2 / (4 * (a : ℂ))) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(ω : ℂ) ^ 2 / (4 * (a : ℂ))) =
        ((Real.exp (-ω ^ 2 / (4 * a)) : ℝ) : ℂ) := by
      rw [show -(ω : ℂ) ^ 2 / (4 * (a : ℂ)) = ((-ω ^ 2 / (4 * a) : ℝ) : ℂ) by
        push_cast; ring]
      exact (Complex.ofReal_exp _).symm
    rw [hcpow, hexp, Complex.ofReal_mul]
  calc ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (ω * x)
      = ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re := by rw [← hlhs]
    _ = (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re := hre
    _ = (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(ω : ℂ) ^ 2 / (4 * (a : ℂ)))).re := by rw [hgauss]
    _ = ((Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) : ℝ) : ℂ).re := by
        rw [hrhs]
    _ = Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := Complex.ofReal_re _

/-- The Gaussian first moment: for `0 < a`,
`∫ x, x e^{-a x²} sin(ω x) = (ω / 2a) √(π/a) e^{-ω²/(4a)}`. -/
theorem integral_mul_exp_neg_mul_sq_mul_sin {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) * Real.sin (ω * x) =
      ω / (2 * a) * Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := by
  let F : ℝ → ℝ → ℝ := fun w x => Real.exp (-a * x ^ 2) * Real.cos (w * x)
  let F' : ℝ → ℝ → ℝ := fun w x => -(x * Real.exp (-a * x ^ 2) * Real.sin (w * x))
  have hbound_int : Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) := by
    have h := (integrable_mul_exp_neg_mul_sq ha).norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h
  have hF_int : Integrable (F ω) := by
    dsimp only [F]
    exact integrable_exp_neg_mul_sq_mul_cos ha ω
  have hF_meas : ∀ᶠ w in 𝓝 ω, AEStronglyMeasurable (F w) volume :=
    Eventually.of_forall fun w => by
      have hc : Continuous (F w) := by dsimp only [F]; fun_prop
      exact hc.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ω) volume := by
    have hc : Continuous (F' ω) := by dsimp only [F']; fun_prop
    exact hc.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume : Measure ℝ), ∀ w ∈ (Set.univ : Set ℝ),
      ‖F' w x‖ ≤ |x| * Real.exp (-a * x ^ 2) := by
    refine Eventually.of_forall fun x w _ => ?_
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have h_diff : ∀ᵐ x ∂(volume : Measure ℝ), ∀ w ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · x) (F' w x) w := by
    refine Eventually.of_forall fun x w _ => ?_
    dsimp only [F, F']
    have h1 : HasDerivAt (fun w : ℝ => w * x) x w := by
      simpa only [one_mul] using (hasDerivAt_id' w).mul_const x
    have h2 : HasDerivAt (fun w : ℝ => Real.cos (w * x)) (-Real.sin (w * x) * x) w :=
      h1.cos
    have h3 := h2.const_mul (Real.exp (-a * x ^ 2))
    exact h3.congr_deriv (by ring)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun x : ℝ => |x| * Real.exp (-a * x ^ 2))
    (s := Set.univ) (x₀ := ω) Filter.univ_mem hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff
  have hclosed : (fun w : ℝ => ∫ x : ℝ, F w x) =
      fun w : ℝ => Real.sqrt (Real.pi / a) * Real.exp (-w ^ 2 / (4 * a)) := by
    funext w
    dsimp only [F]
    exact integral_exp_neg_mul_sq_mul_cos ha w
  rw [hclosed] at hderiv
  have hclosed_deriv : HasDerivAt
      (fun w : ℝ => Real.sqrt (Real.pi / a) * Real.exp (-w ^ 2 / (4 * a)))
      (-(ω / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a))) ω := by
    have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * ω) ω := by
      simpa using hasDerivAt_pow 2 ω
    have hneg : HasDerivAt (fun w : ℝ => -(w ^ 2)) (-(2 * ω)) ω := hsq.neg
    have hinner : HasDerivAt (fun w : ℝ => -(w ^ 2) / (4 * a)) (-(2 * ω) / (4 * a)) ω :=
      hneg.div_const (4 * a)
    have hexp : HasDerivAt (fun w : ℝ => Real.exp (-w ^ 2 / (4 * a)))
        (Real.exp (-ω ^ 2 / (4 * a)) * (-(2 * ω) / (4 * a))) ω :=
      hinner.exp
    have hmul := hexp.const_mul (Real.sqrt (Real.pi / a))
    refine hmul.congr_deriv ?_
    have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha.ne'
    have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha.ne'
    have hcoef' : (2 * ω) / (4 * a) = ω / (2 * a) := by
      rw [div_eq_div_iff h4a h2a]
      ring
    have hcoef : (-(2 * ω)) / (4 * a) = -(ω / (2 * a)) := by
      rw [neg_div, hcoef']
    rw [hcoef]
    ring
  have heq : ∫ x : ℝ, F' ω x =
      -(ω / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) :=
    hderiv.unique hclosed_deriv
  have hneg' : ∫ x : ℝ, F' ω x = -(∫ x : ℝ, x * Real.exp (-a * x ^ 2) * Real.sin (ω * x)) := by
    dsimp only [F']
    rw [integral_neg]
  have hsub : -(∫ x : ℝ, x * Real.exp (-a * x ^ 2) * Real.sin (ω * x)) =
      -(ω / (2 * a) * Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a))) := by
    rw [← hneg', heq]
    ring
  linarith [hsub]

/-- The printed line of p. 260: for `0 < K`,
`∫ t, t e^{-(t/K)²} sin(2tξ) = √π K³ ξ e^{-(ξK)²}`.  The hypothesis `0 < K` is not
printed; see the module docstring. -/
theorem integral_mul_exp_neg_sq_div_mul_sin {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    ∫ t : ℝ, t * Real.exp (-(t / K) ^ 2) * Real.sin (2 * t * ξ) =
      Real.sqrt Real.pi * K ^ 3 * ξ * Real.exp (-(ξ * K) ^ 2) := by
  have ha : 0 < 1 / K ^ 2 := by positivity
  have h := integral_mul_exp_neg_mul_sq_mul_sin ha (2 * ξ)
  have hexp : ∀ t : ℝ, Real.exp (-(t / K) ^ 2) = Real.exp (-(1 / K ^ 2) * t ^ 2) := by
    intro t
    congr 1
    field_simp [hK.ne']
  have hsin : ∀ t : ℝ, Real.sin (2 * t * ξ) = Real.sin ((2 * ξ) * t) := by
    intro t
    congr 1
    ring
  have hlhs : (∫ t : ℝ, t * Real.exp (-(t / K) ^ 2) * Real.sin (2 * t * ξ)) =
      ∫ t : ℝ, t * Real.exp (-(1 / K ^ 2) * t ^ 2) * Real.sin ((2 * ξ) * t) := by
    simp_rw [hexp, hsin]
  have hcoef : (2 * ξ) / (2 * (1 / K ^ 2)) = ξ * K ^ 2 := by
    field_simp [hK.ne']
  have hsqrt : Real.sqrt (Real.pi / (1 / K ^ 2)) = Real.sqrt Real.pi * K := by
    rw [show Real.pi / (1 / K ^ 2) = Real.pi * K ^ 2 by field_simp [hK.ne'],
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hK.le]
  have hexp2 : Real.exp (-(2 * ξ) ^ 2 / (4 * (1 / K ^ 2))) = Real.exp (-(ξ * K) ^ 2) := by
    congr 1
    field_simp [hK.ne']
    ring
  rw [hlhs, h, hcoef, hsqrt, hexp2]
  ring

end DIGaussianFirstMoment

end GoldbachCircleToolkit
