import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Vertical-line algebra of the inverse Mellin transform

Mathlib defines the inverse Mellin transform on the vertical line `Re s = sigma` as

`mellinInv sigma f x = (1 / (2 * pi)) • ∫ y : R, x ^ (-(sigma + y * I)) • f (sigma + y * I)`

(`Mathlib/Analysis/MellinTransform.lean`, definition `mellinInv`). The only two
statements about it in Mathlib are the Fourier reformulation
`mellinInv_eq_fourierInv` and the inversion identity `mellinInv_mellin_eq`, both in
`Mathlib/Analysis/MellinInversion.lean`. Neither says when the defining vertical
integral converges, and nothing records that `mellinInv` is additive or
complex-linear in its kernel argument.

This module supplies that missing algebraic layer, for complex kernels
`f : Complex → Complex`:

* `integrable_mellinInv_integrand` — if the kernel is vertically integrable at
  `sigma` and `0 < x`, then the `mellinInv` integrand is integrable, so the
  defining integral converges absolutely;
* `norm_mellinInv_le` — the matching quantitative bound
  `‖mellinInv sigma f x‖ ≤ (1 / (2 * pi)) * x ^ (-sigma) * ∫ y, ‖f (sigma + y * I)‖`;
* `mellinInv_add`, `mellinInv_sub` — additivity on the vertically integrable cone;
* `mellinInv_const_smul` — complex scalar multiplication.

## Why the hypotheses are what they are

`mellinInv` is a Bochner integral, and `integral_add` needs both summands
integrable, so additivity is not a formal consequence of the definition. Take a
vertically integrable `f` with `mellinInv sigma f x` nonzero and put
`g = -f + h` with `h` not vertically integrable; then `f + g = h` is not
vertically integrable either, so by `integral_undef` the left-hand side is `0`,
while the right-hand side keeps `mellinInv sigma f x`. Hence the two additivity
results below carry `Complex.VerticalIntegrable` for both summands.

The factor `x ^ (-(sigma + y * I))` has modulus `x ^ (-sigma)` when `0 < x`,
which is exactly what makes the transfer in `integrable_mellinInv_integrand` a
bounded-factor argument. For `x < 0` that modulus is instead
`|x| ^ (-sigma) * Real.exp (Real.pi * y)`, unbounded in `y`, so no bounded-factor
argument is available and the two additivity results carry `0 < x`.

Scalar multiplication carries no hypothesis at all: it is a property of the
Bochner integral (`integral_smul`), not of convergence. So `mellinInv` is
complex-linear in its kernel for every kernel whatsoever, while the additive
structure is only available on the vertically integrable cone.

No Mellin convergence, growth or analyticity hypothesis appears below;
`Complex.VerticalIntegrable` is the only analytic input.
-/

public section

namespace GoldbachCircleToolkit
namespace MellinInvVertical

open MeasureTheory

/-- Along the vertical line `Re s = sigma`, the factor `x ^ (-(sigma + y I))` has
constant modulus `x ^ (-sigma)` for positive `x`, so a vertically integrable
kernel produces an integrable `mellinInv` integrand: the defining integral of the
inverse Mellin transform converges absolutely. -/
theorem integrable_mellinInv_integrand {f : ℂ → ℂ} {σ x : ℝ} (hx : 0 < x)
    (hf : Complex.VerticalIntegrable f σ) :
    Integrable (fun y : ℝ => (x : ℂ) ^ (-(σ + y * Complex.I)) • f (σ + y * Complex.I)) := by
  have hbound : Integrable (fun y : ℝ => x ^ (-σ) * ‖f (σ + y * Complex.I)‖) :=
    hf.norm.const_mul (x ^ (-σ))
  refine Integrable.mono' hbound ?_ ?_
  · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hcont : Continuous fun y : ℝ => (x : ℂ) ^ (-(σ + y * Complex.I)) :=
      (continuous_const_cpow' hx0).comp (by fun_prop)
    exact hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable
  · filter_upwards with y
    have hre : (-(σ + y * Complex.I)).re = -σ := by simp
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]

/-- The quantitative form of `integrable_mellinInv_integrand`: on the vertical
line the inverse Mellin transform is bounded by `1 / (2 pi)` times the modulus of
the vertical factor times the vertical `L¹` norm of the kernel. The triangle
inequality behind this bound needs no hypothesis; it is vertical integrability
(`integrable_mellinInv_integrand`) that makes the right-hand side finite rather
than an `integral_undef` zero. -/
theorem norm_mellinInv_le {f : ℂ → ℂ} {σ x : ℝ} (hx : 0 < x) :
    ‖mellinInv σ f x‖ ≤
      (1 / (2 * Real.pi)) * (x ^ (-σ) * ∫ y : ℝ, ‖f (σ + y * Complex.I)‖) := by
  have hc : ‖(1 / (2 * Real.pi) : ℝ)‖ = 1 / (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm : ∀ y : ℝ, ‖(x : ℂ) ^ (-(σ + y * Complex.I)) • f (σ + y * Complex.I)‖
      = x ^ (-σ) * ‖f (σ + y * Complex.I)‖ := by
    intro y
    have hre : (-(σ + y * Complex.I)).re = -σ := by simp
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  have h2 : (∫ y : ℝ, ‖(x : ℂ) ^ (-(σ + y * Complex.I)) • f (σ + y * Complex.I)‖)
      = x ^ (-σ) * ∫ y : ℝ, ‖f (σ + y * Complex.I)‖ := by
    simp_rw [hnorm]
    exact integral_const_mul _ _
  simp only [mellinInv]
  rw [norm_smul, hc, ← h2]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- Additivity of the inverse Mellin transform in its kernel, on the vertically
integrable cone. Both summands must be vertically integrable and `0 < x`; see the
module notes for why neither hypothesis can be dropped. -/
theorem mellinInv_add {f g : ℂ → ℂ} {σ x : ℝ} (hx : 0 < x)
    (hf : Complex.VerticalIntegrable f σ) (hg : Complex.VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s + g s) x = mellinInv σ f x + mellinInv σ g x := by
  have hf' := integrable_mellinInv_integrand (f := f) hx hf
  have hg' := integrable_mellinInv_integrand (f := g) hx hg
  simp only [mellinInv]
  rw [← smul_add, ← integral_add hf' hg']
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  exact smul_add _ _ _

/-- Complex scalar multiplication of the inverse Mellin transform in its kernel.
This holds for every kernel and every `x`, with no integrability or positivity
hypothesis, because it is a property of the Bochner integral itself. -/
theorem mellinInv_const_smul (c : ℂ) (f : ℂ → ℂ) (σ x : ℝ) :
    mellinInv σ (fun s => c • f s) x = c • mellinInv σ f x := by
  simp only [mellinInv]
  have hcongr : (∫ y : ℝ, (x : ℂ) ^ (-(σ + y * Complex.I)) • (c • f (σ + y * Complex.I)))
      = ∫ y : ℝ, c • ((x : ℂ) ^ (-(σ + y * Complex.I)) • f (σ + y * Complex.I)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    exact smul_comm _ _ _
  rw [hcongr, integral_smul]
  rw [smul_comm]

/-- Subtraction form of `mellinInv_add`, obtained from additivity of the Bochner
integral for the difference of two vertically integrable kernels. -/
theorem mellinInv_sub {f g : ℂ → ℂ} {σ x : ℝ} (hx : 0 < x)
    (hf : Complex.VerticalIntegrable f σ) (hg : Complex.VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s - g s) x = mellinInv σ f x - mellinInv σ g x := by
  have hf' := integrable_mellinInv_integrand (f := f) hx hf
  have hg' := integrable_mellinInv_integrand (f := g) hx hg
  simp only [mellinInv]
  rw [← smul_sub, ← integral_sub hf' hg']
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  exact smul_sub _ _ _

end MellinInvVertical
end GoldbachCircleToolkit
