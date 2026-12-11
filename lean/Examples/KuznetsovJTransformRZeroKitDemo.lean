import GoldbachCircleToolkit.KuznetsovJTransformRZeroKit

/-!
# Worked example for `KuznetsovJTransformRZeroKit`

Concrete restatements of the uniform control of the normalized Maass `J` kernel
of (1.22) near spectral parameter zero and of the resulting removable value of
the windowed transform on a compact positive window.  The example does not
prove the Kuznetsov trace formula, either Kuznetsov identity, the positive-axis
version of the transform, the `K` transform, any estimate of
Deshouillers--Iwaniec, or any step of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set Filter
open scoped Topology

/-- The normalized kernel of (1.22) is bounded uniformly in the spectral
parameter near zero and in the argument on a compact positive window. -/
theorem exists_norm_maassJ_normalized_kernel_leDemo {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r x : ℝ), 0 < |r| → |r| ≤ 1 / 2 → x ∈ Icc a b →
      ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((Complex.besselJ (2 * Complex.I * (r : ℂ)) (x : ℂ) -
          Complex.besselJ (-2 * Complex.I * (r : ℂ)) (x : ℂ)) * (2 * Complex.I)⁻¹)‖ ≤ C :=
  GoldbachCircleToolkit.KuznetsovJTransformRZero.exists_norm_maassJ_normalized_kernel_le ha

/-- For the constant test function `1` on a compact positive window, the
windowed Maass `J` transform of (1.22) tends, as `r -> 0`, to the integral over
the window of `2 * (d/dnu) J_nu(x)|_{nu = 0} dx / x`. -/
theorem tendsto_maassJTransform_zero_constDemo {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then
        GoldbachCircleToolkit.KuznetsovBesselTransforms.maassJTransform r hr
          (fun _ : ℝ ↦ (1 : ℂ)) a b
      else 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Icc a b,
        (2 * deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) 0) * (1 : ℂ) *
          ((x⁻¹ : ℝ) : ℂ))) :=
  GoldbachCircleToolkit.KuznetsovJTransformRZero.tendsto_maassJTransform_zero ha
    continuous_const

end GoldbachCircleToolkitExamples
