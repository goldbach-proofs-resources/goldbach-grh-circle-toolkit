import GoldbachCircleToolkit.KuznetsovJTransformRZeroOriginKit

/-!
# Worked example for `KuznetsovJTransformRZeroOriginKit`

Concrete restatements of the uniform control of the normalized Maass `J` kernel of (1.22)
near spectral parameter zero on a half-open window `(0,b]` that meets the origin, and of
the resulting removable value of the windowed transform on `[0,b]`.  The test function is
the tent on `[0,b]` multiplied by `x^2`, so that the logarithmic weight
`(2 + |log (x / 2)|) * |phi x| / x` is integrable at the origin.  The example does not
prove the Kuznetsov trace formula, either Kuznetsov identity, the positive-axis version
of the transform, the `K` transform, any estimate of Deshouillers--Iwaniec, or any step
of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set Filter
open scoped Topology
open GoldbachCircleToolkit.KuznetsovBesselTransforms
open GoldbachCircleToolkit.KuznetsovJTransformRZeroOrigin

/-- The tent test function on the window `[0,b]`, cast to the complex numbers. -/
private noncomputable def tentTest (b : ℝ) (x : ℝ) : ℂ :=
  ((max 0 (min x (b - x)) : ℝ) : ℂ)

private theorem continuous_tentTest (b : ℝ) : Continuous (tentTest b) := by
  unfold tentTest
  exact Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_id.min (continuous_const.sub continuous_id)))

/-- A test function on `[0,b]` built from the tent multiplied by `x^2`.  For
`0 < x ≤ b / 2` the tent equals `x`, so the function behaves like `x^3` near the
origin, which makes its logarithmic weight integrable there. -/
private noncomputable def originTest (b : ℝ) (x : ℝ) : ℂ :=
  ((x : ℂ) ^ 2) * tentTest b x

private theorem continuous_originTest (b : ℝ) : Continuous (originTest b) := by
  unfold originTest
  exact (Complex.continuous_ofReal.pow 2).mul (continuous_tentTest b)

/-- The logarithmic weight of the dominating function on the window `[0,b]`. -/
private noncomputable def weight (b : ℝ) (x : ℝ) : ℝ :=
  (2 + |Real.log (x / 2)|) * ‖originTest b x‖ * x⁻¹

/-- A continuous function that agrees with `weight b` on the window `[0,b]`. -/
private noncomputable def weightAux (b : ℝ) (x : ℝ) : ℝ :=
  (2 * x + |x * Real.log x - x * Real.log 2|) * max 0 (min x (b - x))

private theorem continuous_weightAux (b : ℝ) : Continuous (weightAux b) := by
  unfold weightAux
  have h1 : Continuous (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ ↦ x * Real.log 2) := continuous_id.mul continuous_const
  have h3 : Continuous (fun x : ℝ ↦ 2 * x) := continuous_const.mul continuous_id
  have h4 : Continuous (fun x : ℝ ↦ max 0 (min x (b - x))) :=
    continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))
  exact ((h3.add (h1.sub h2).abs).mul h4)

private theorem weightAux_eq_weight (b : ℝ) :
    EqOn (weightAux b) (weight b) (Icc 0 b) := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hm : 0 ≤ max 0 (min x (b - x)) := le_max_left 0 _
  have hnorm : ‖((x : ℂ) ^ 2) * ((max 0 (min x (b - x)) : ℝ) : ℂ)‖ =
      x ^ 2 * max 0 (min x (b - x)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hx0, abs_of_nonneg hm]
  simp only [weightAux, weight, originTest, tentTest]
  rw [hnorm]
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 hne.symm
    have hlog : Real.log (x / 2) = Real.log x - Real.log 2 :=
      Real.log_div hxpos.ne' (by norm_num)
    have hx2 : x ^ 2 * x⁻¹ = x := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hxpos.ne', mul_one]
    have hA : |x * Real.log x - x * Real.log 2| = x * |Real.log x - Real.log 2| := by
      rw [← mul_sub, abs_mul, abs_of_pos hxpos]
    rw [hlog, hA]
    calc (2 * x + x * |Real.log x - Real.log 2|) * max 0 (min x (b - x))
        = (2 + |Real.log x - Real.log 2|) * max 0 (min x (b - x)) * x := by ring
      _ = (2 + |Real.log x - Real.log 2|) * max 0 (min x (b - x)) * (x ^ 2 * x⁻¹) := by
          rw [hx2]
      _ = (2 + |Real.log x - Real.log 2|) * (x ^ 2 * max 0 (min x (b - x))) * x⁻¹ := by ring

private theorem integrableOn_weight (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (2 + |Real.log (x / 2)|) * ‖originTest b x‖ * x⁻¹) (Icc 0 b) :=
  (continuous_weightAux b).integrableOn_Icc.congr_fun (weightAux_eq_weight b) measurableSet_Icc

/-- The normalized kernel of (1.22) is bounded by a constant times
`2 + |log (x / 2)|` uniformly in the spectral parameter near zero and in the argument
on the half-open window `(0,b]` that meets the origin.  This restates
`KuznetsovJTransformRZeroOrigin.exists_norm_maassJ_normalized_kernel_le_of_origin`,
the window-meeting-the-origin form of
`KuznetsovJTransformRZero.exists_norm_maassJ_normalized_kernel_le`. -/
theorem exists_norm_maassJ_normalized_kernel_le_originDemo {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r x : ℝ), 0 < |r| → |r| ≤ 1 / 2 → x ∈ Ioc 0 b →
      ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((Complex.besselJ (2 * Complex.I * (r : ℂ)) (x : ℂ) -
          Complex.besselJ (-2 * Complex.I * (r : ℂ)) (x : ℂ)) * (2 * Complex.I)⁻¹)‖ ≤
        C * (2 + |Real.log (x / 2)|) :=
  exists_norm_maassJ_normalized_kernel_le_of_origin hb

/-- For the tent test function on `[0,b]` multiplied by `x^2`, the windowed Maass `J`
transform of (1.22) tends, as `r -> 0`, to the integral over `[0,b]` of
`2 * (d/dnu) J_nu(x)|_{nu = 0} * phi(x) dx / x`.  This instantiates
`KuznetsovJTransformRZeroOrigin.tendsto_maassJTransform_zero_of_origin`, the
window-meeting-the-origin form of `KuznetsovJTransformRZero.tendsto_maassJTransform_zero`. -/
theorem tendsto_maassJTransform_zero_originDemo {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJTransform r hr (originTest b) 0 b else 0)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Icc 0 b,
        (2 * deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) 0) * originTest b x *
          ((x⁻¹ : ℝ) : ℂ))) :=
  tendsto_maassJTransform_zero_of_origin hb (continuous_originTest b) (integrableOn_weight b)

end GoldbachCircleToolkitExamples
