/-
Half-line Beta integral.

For real `a`, `b` with `0 < a` and `0 < b`,

  ∫ x in (0, ∞), x ^ (a - 1) / (1 + x) ^ (a + b) = B(a, b),

where `B` is `ProbabilityTheory.beta`, the real Beta function
`Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)`.

Mathlib has the Beta integral only over the unit interval in complex form
(`Complex.betaIntegral`), together with `ProbabilityTheory.beta_eq_betaIntegralReal`,
which relates that complex integral to the real normalising constant.  The half-line
form with real exponents was missing.  It is the standard entry point for integrals of
the shape `x ^ (s - 1) / (1 + x)`: with it, such an integral is a Beta value rather
than something needing a contour argument.

The proof maps the unit interval onto the half line by `t ↦ t / (1 - t)`.  Its
derivative is `1 / (1 - t) ^ 2` and `1 + t / (1 - t) = (1 - t)⁻¹`, so the pullback of
`x ^ (a - 1) / (1 + x) ^ (a + b)` multiplied by the Jacobian collapses to
`t ^ (a - 1) * (1 - t) ^ (b - 1)`, the integrand of the unit-interval Beta integral.

Main results:

* `integral_rpow_div_one_add_rpow_eq_beta` : the identity above;
* `integral_rpow_div_one_add_rpow_eq_Gamma` : the same with the Beta value expanded;
* `integral_rpow_div_one_add_eq_pi_div_sin` : the case `b = 1 - s`, which gives
  `∫ x in (0, ∞), x ^ (s - 1) / (1 + x) = π / sin (π * s)` for `0 < s < 1`;
* `beta_eq_integral_Ioo` : `ProbabilityTheory.beta a b` as an integral over `(0, 1)`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/
import Mathlib

noncomputable section

namespace GoldbachCircleToolkit.BetaHalfLine

open MeasureTheory Set intervalIntegral

open scoped Real Topology

/-! ## The pointwise algebra of the substitution -/

/-- On `(0, 1)`, the Jacobian factor `1 / (1 - t) ^ 2` of `t ↦ t / (1 - t)` together with the
pullback of `x ↦ x ^ (a - 1) / (1 + x) ^ (a + b)` is exactly `t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
private lemma smul_comp_eq {a b t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |1 / (1 - t) ^ 2| * ((t / (1 - t)) ^ (a - 1) / (1 + t / (1 - t)) ^ (a + b))
      = t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  have ht : (0 : ℝ) < 1 - t := by linarith
  -- `1 + t / (1 - t) = (1 - t)⁻¹`
  have hne : (1 - t) ≠ 0 := by linarith
  have h1 : 1 + t / (1 - t) = (1 - t)⁻¹ := by
    field_simp
    ring
  -- pull the powers apart
  have h2 : (t / (1 - t)) ^ (a - 1) = t ^ (a - 1) * (1 - t) ^ (-(a - 1)) := by
    rw [Real.div_rpow ht0.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  have h3 : (1 + t / (1 - t)) ^ (a + b) = (1 - t) ^ (-(a + b)) := by
    rw [h1, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have h4 : |1 / (1 - t) ^ 2| = (1 - t) ^ (-2 : ℝ) := by
    rw [abs_of_pos (by apply div_pos one_pos; exact pow_pos ht 2), one_div,
      ← Real.rpow_two (1 - t), ← Real.rpow_neg ht.le]
  have h5 : ((1 - t) ^ (-(a + b)))⁻¹ = (1 - t) ^ (a + b) := by
    rw [← Real.rpow_neg ht.le (-(a + b)), neg_neg]
  rw [h2, h3, h4, div_eq_mul_inv, h5]
  have e1 : (1 - t) ^ (-(a - 1)) * (1 - t) ^ (a + b) = (1 - t) ^ (b + 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have e2 : (1 - t) ^ (-2 : ℝ) * (1 - t) ^ (b + 1) = (1 - t) ^ (b - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc (1 - t) ^ (-2 : ℝ) * (t ^ (a - 1) * (1 - t) ^ (-(a - 1)) * (1 - t) ^ (a + b))
      = t ^ (a - 1) * ((1 - t) ^ (-(a - 1)) * (1 - t) ^ (a + b)) * (1 - t) ^ (-2 : ℝ) := by
        ring
    _ = t ^ (a - 1) * (1 - t) ^ (b + 1) * (1 - t) ^ (-2 : ℝ) := by rw [e1]
    _ = t ^ (a - 1) * ((1 - t) ^ (-2 : ℝ) * (1 - t) ^ (b + 1)) := by ring
    _ = t ^ (a - 1) * (1 - t) ^ (b - 1) := by rw [e2]

/-! ## The image of `(0, 1)` under `t ↦ t / (1 - t)` -/

/-- `t ↦ t / (1 - t)` maps `(0, 1)` onto `(0, ∞)`. -/
private lemma image_div_one_sub_Ioo :
    (fun t : ℝ => t / (1 - t)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact div_pos ht0 (sub_pos.mpr ht1)
  · intro hx
    have hx0 : (0 : ℝ) < x := hx
    have hx1 : (1 + x) ≠ 0 := ne_of_gt (by linarith)
    have hmem : x / (1 + x) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hx0 (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith
    refine ⟨x / (1 + x), hmem, ?_⟩
    have h2 : 1 - x / (1 + x) = (1 + x)⁻¹ := by
      field_simp
      ring
    show x / (1 + x) / (1 - x / (1 + x)) = x
    rw [h2, div_inv_eq_mul, div_mul_cancel₀ x hx1]

/-! ## The change of variables -/

/-- The half-line Beta integral equals the `(0, 1)` Beta integral.

No positivity or convergence hypothesis is needed: for exponents where either side
diverges, both sides are the junk value `0` of the Bochner integral. -/
theorem integral_Ioi_eq_integral_Ioo (a b : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (1 + x) ^ (a + b)
      = ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => t / (1 - t)) (1 / (1 - t) ^ 2) (Ioo (0 : ℝ) 1) t := by
    intro t ht
    obtain ⟨-, ht1⟩ := ht
    have h : HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - t) ^ 2) t := by
      have h₁ : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      have h₂ : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using HasDerivAt.const_sub (c := (1 : ℝ)) (hasDerivAt_id t)
      have hne : (1 - t) ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
      have := h₁.div h₂ hne
      convert this using 1
      ring
    exact h.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t / (1 - t)) (Ioo (0 : ℝ) 1) := by
    intro u hu v hv h
    obtain ⟨-, hu1⟩ := hu
    obtain ⟨-, hv1⟩ := hv
    have hu' : (1 - u) ≠ 0 := ne_of_gt (sub_pos.mpr hu1)
    have hv' : (1 - v) ≠ 0 := ne_of_gt (sub_pos.mpr hv1)
    rw [div_eq_div_iff hu' hv'] at h
    ring_nf at h
    linarith
  have key := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo hderiv hinj (fun x : ℝ => x ^ (a - 1) / (1 + x) ^ (a + b))
  rw [image_div_one_sub_Ioo] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  simpa only [smul_eq_mul] using smul_comp_eq (a := a) (b := b) ht.1 ht.2

/-! ## Identifying the `(0, 1)` integral with `ProbabilityTheory.beta` -/

/-- `ProbabilityTheory.beta a b` (the real Beta function `Γ a * Γ b / Γ (a + b)`) equals the
`(0, 1)` Beta integral of the real integrand `t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
theorem beta_eq_integral_Ioo (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b
      = ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith [ht.1, ht.2]
  · -- integrability, needed by `integral_re`
    have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
      (by simpa using ha) (by simpa using hb)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    simpa only [IntegrableOn] using h

/-! ## Main theorem -/

/-- **The half-line Beta integral.**  For `a, b > 0`,
`∫ x in (0, ∞), x ^ (a - 1) / (1 + x) ^ (a + b) = B(a, b)`. -/
theorem integral_rpow_div_one_add_rpow_eq_beta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (1 + x) ^ (a + b) = ProbabilityTheory.beta a b := by
  rw [beta_eq_integral_Ioo a b ha hb]
  exact integral_Ioi_eq_integral_Ioo a b

/-- The same identity with the Beta function written out in terms of `Real.Gamma`. -/
theorem integral_rpow_div_one_add_rpow_eq_Gamma (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (1 + x) ^ (a + b)
      = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [integral_rpow_div_one_add_rpow_eq_beta a b ha hb]
  rfl

/-- **Euler's reflection formula, integral form.**  The `b = 1 - s` case of the
half-line Beta integral: for `0 < s < 1`,
`∫ x in (0, ∞), x ^ (s - 1) / (1 + x) = π / sin (π s)`.

The exponent bookkeeping is `a + b = s + (1 - s) = 1`, so `(1 + x) ^ (a + b)` is
`(1 + x) ^ (1 : ℝ) = 1 + x`; the Beta value collapses through `Real.Gamma_one` and
then Euler's reflection formula `Real.Gamma_mul_Gamma_one_sub`. -/
theorem integral_rpow_div_one_add_eq_pi_div_sin {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) = Real.pi / Real.sin (Real.pi * s) := by
  have hb : 0 < 1 - s := by linarith
  have hsum : s + (1 - s) = 1 := by ring
  have hbeta : ProbabilityTheory.beta s (1 - s)
      = Real.Gamma s * Real.Gamma (1 - s) / Real.Gamma (s + (1 - s)) := rfl
  have key := integral_rpow_div_one_add_rpow_eq_beta s (1 - s) h0 hb
  rw [hsum] at key
  simp only [Real.rpow_one] at key
  rw [hbeta, hsum, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub] at key
  exact key

end GoldbachCircleToolkit.BetaHalfLine
