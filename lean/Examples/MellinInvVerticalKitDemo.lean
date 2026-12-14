import GoldbachCircleToolkit.MellinInvVerticalKit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# End-to-End Demo for `MellinInvVerticalKit`

Contributed by `@Dr-HeartBeat` under Apache-2.0.

The vertical line is the shift `re = 1` (`sigma = 1`) and the evaluation point
is `x = 1 / 2`. The concrete kernel is the Gaussian `s |-> exp (-(Im s)^2)`,
whose vertical sections `y |-> gaussKernel (sigma + y * I)` are ordinary real
Gaussians; this lets the demo discharge the hypothesis
`Complex.VerticalIntegrable gaussKernel sigma` instead of assuming it.

The first two theorems instantiate the integrability criterion and its
quantitative bound, the next three instantiate the additive and the scalar laws
on the Gaussian kernel, and the last three are degenerate instances: scalar
multiplication is unconditional, so it survives at a point `x < 0` where the
additive laws cannot be applied, and the zero kernel has zero inverse Mellin
transform on every line and at every point.
-/

namespace GoldbachCircleToolkit.Examples

open MeasureTheory Complex GoldbachCircleToolkit.MellinInvVertical

/-- The Gaussian test kernel `s |-> exp (-(Im s)^2)`. -/
noncomputable def gaussKernel (s : ℂ) : ℂ := Complex.exp (-((s.im : ℂ) ^ 2))

/-- The vertical sections of the Gaussian kernel are integrable on every
vertical line, so `gaussKernel` is a vertically integrable kernel. -/
theorem gaussKernel_verticalIntegrable (σ : ℝ) : Complex.VerticalIntegrable gaussKernel σ := by
  have hg : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine hg.ofReal.congr (Filter.Eventually.of_forall fun y : ℝ => ?_)
  change (Real.exp (-(1 : ℝ) * y ^ 2) : ℂ)
    = Complex.exp (-(((((σ : ℂ) + (y : ℂ) * Complex.I)).im : ℂ) ^ 2))
  rw [show ((σ : ℂ) + (y : ℂ) * Complex.I).im = y by simp]
  rw [show -(1 : ℝ) * y ^ 2 = -(y ^ 2) by ring]
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]

/-- On the line `re = 1` and at `x = 1 / 2` the `mellinInv` integrand of the
Gaussian kernel is integrable. -/
theorem gaussKernel_integrable_integrand :
    Integrable (fun y : ℝ =>
      ((1 / 2 : ℝ) : ℂ) ^ (-(1 + y * Complex.I)) • gaussKernel (1 + y * Complex.I)) :=
  integrable_mellinInv_integrand (by norm_num) (gaussKernel_verticalIntegrable 1)

/-- The norm bound for the Gaussian kernel on the line `re = 1` at `x = 1 / 2`. -/
theorem gaussKernel_norm_bound :
    ‖mellinInv 1 gaussKernel (1 / 2)‖ ≤
      (1 / (2 * Real.pi)) *
        ((1 / 2 : ℝ) ^ (-1 : ℝ) * ∫ y : ℝ, ‖gaussKernel (1 + y * Complex.I)‖) :=
  norm_mellinInv_le (by norm_num)

/-- Additivity of `mellinInv` in its kernel, instantiated with the Gaussian
kernel on the line `re = 1` and `x = 1 / 2`. -/
theorem gaussKernel_mellinInv_add :
    mellinInv 1 (fun s => gaussKernel s + gaussKernel s) (1 / 2) =
      mellinInv 1 gaussKernel (1 / 2) + mellinInv 1 gaussKernel (1 / 2) :=
  mellinInv_add (by norm_num) (gaussKernel_verticalIntegrable 1) (gaussKernel_verticalIntegrable 1)

/-- Subtraction form of additivity, instantiated with the Gaussian kernel. -/
theorem gaussKernel_mellinInv_sub :
    mellinInv 1 (fun s => gaussKernel s - gaussKernel s) (1 / 2) =
      mellinInv 1 gaussKernel (1 / 2) - mellinInv 1 gaussKernel (1 / 2) :=
  mellinInv_sub (by norm_num) (gaussKernel_verticalIntegrable 1) (gaussKernel_verticalIntegrable 1)

/-- Complex scalar multiplication in the kernel, with scalar `3`, on the Gaussian
kernel. -/
theorem gaussKernel_mellinInv_const_smul :
    mellinInv 1 (fun s => (3 : ℂ) • gaussKernel s) (1 / 2) =
      (3 : ℂ) • mellinInv 1 gaussKernel (1 / 2) :=
  mellinInv_const_smul 3 gaussKernel 1 (1 / 2)

/-- Degenerate instance: the scalar law needs no positivity of `x`, so it still
holds at `x = -1`, and a zero scalar kills the inverse Mellin transform. -/
theorem gaussKernel_mellinInv_zero_smul_degenerate :
    mellinInv 1 (fun s => (0 : ℂ) • gaussKernel s) (-1) = 0 := by
  rw [mellinInv_const_smul (0 : ℂ) gaussKernel 1 (-1), zero_smul]

/-- Degenerate instance: the zero kernel has zero inverse Mellin transform on
every vertical line and at every point. -/
theorem zeroKernel_mellinInv_degenerate (σ x : ℝ) :
    mellinInv σ (fun _ => (0 : ℂ)) x = 0 := by
  simp [mellinInv, integral_zero, smul_zero]

/-- Degenerate instance: at the point `x = 0` the scalar law still applies, even
though `0 < x` fails there as well. -/
theorem gaussKernel_mellinInv_at_zero_degenerate :
    mellinInv 1 (fun s => (2 : ℂ) • gaussKernel s) 0 =
      (2 : ℂ) • mellinInv 1 gaussKernel 0 :=
  mellinInv_const_smul 2 gaussKernel 1 0

end GoldbachCircleToolkit.Examples
