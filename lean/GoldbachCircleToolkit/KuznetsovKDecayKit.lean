import GoldbachCircleToolkit.BesselKImaginaryOrderSharpDecayKit
import GoldbachCircleToolkit.KuznetsovBesselTransformsKit

/-!
# Spectral decay of the windowed Maass K transform

`KuznetsovBesselTransformsKit` defines the windowed continuous-spectrum transform
of Deshouillers--Iwaniec (1.23),

  `maassKTransform r φ a b = (4 / Real.pi * Real.cosh (Real.pi * r)) •
    ∫ x in Icc a b, (imaginaryOrderValue (2 * r) x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)`,

and proves only its algebraic symmetries together with the integrability of its
kernel.  `BesselKImaginaryOrderSharpDecayKit` proves the sharp order-parameter
decay of that kernel.  The prefactor `Real.cosh (Real.pi * r)` is exactly what
makes the sharp decay usable here: the product
`Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi)` equals
`(1 + Real.exp (-2 * |r| * Real.pi)) / 2`, so the exponential factor cancels and
only a `|r| ^ (-1/2)` and a `|r| ^ (-1)` decay survives.

This module combines the two.  For `0 < a` and `3 * b ≤ 2 * |r|`,

  `‖maassKTransform r φ a b‖ ≤
    (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
      (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))) * ∫ x in Icc a b, ‖φ x‖ / x`.

The companion estimate for the Maass J transform on a positive compact window is
`KuznetsovJDecayKit.norm_maassJTransform_le_div_sqrt_spectral`; the J side needs
the Gamma reflection formula, while the K side needs the sharp order-parameter
decay of the kernel.

## What this module does not prove

It does not prove the Kuznetsov trace formula, the removable value at `r = 0`,
either Kuznetsov identity, any estimate of Deshouillers--Iwaniec (including
(1.25), (1.26), (1.27) and Proposition 3), or any step of the hybrid large sieve.
The window is a fixed positive compact interval, so it does not meet `0`, and the
positive-axis transform is not covered.  The constants `24` and `15` are not
claimed to be optimal.  When `r = 0` the hypothesis forces `b ≤ 0 < a`, so the
window is empty and both sides vanish.
-/

public section

open MeasureTheory Set

namespace GoldbachCircleToolkit
namespace KuznetsovBesselTransforms

open BesselK

/-- The identity that turns the sharp kernel decay into a polynomial spectral
bound: `cosh (π r) * exp (-|r| * π) = (1 + exp (-2 * |r| * π)) / 2`. -/
private theorem cosh_mul_exp_neg_abs (r : ℝ) :
    Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi) =
      (1 + Real.exp (-2 * |r| * Real.pi)) / 2 := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, Real.cosh_eq]
    have h1 : Real.exp (Real.pi * r) * Real.exp (-r * Real.pi) = 1 := by
      rw [← Real.exp_add, show Real.pi * r + -r * Real.pi = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (-(Real.pi * r)) * Real.exp (-r * Real.pi) =
        Real.exp (-2 * r * Real.pi) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (Real.exp (Real.pi * r) + Real.exp (-(Real.pi * r))) / 2 * Real.exp (-r * Real.pi)
        = (Real.exp (Real.pi * r) * Real.exp (-r * Real.pi) +
            Real.exp (-(Real.pi * r)) * Real.exp (-r * Real.pi)) / 2 := by ring
      _ = (1 + Real.exp (-2 * r * Real.pi)) / 2 := by rw [h1, h2]
  · have habs : |r| = -r := abs_of_neg hr
    have h3 : -(-r) * Real.pi = r * Real.pi := by ring
    have h4 : -2 * (-r) * Real.pi = 2 * r * Real.pi := by ring
    rw [habs, h3, h4, Real.cosh_eq]
    have h1 : Real.exp (Real.pi * r) * Real.exp (r * Real.pi) =
        Real.exp (2 * r * Real.pi) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(Real.pi * r)) * Real.exp (r * Real.pi) = 1 := by
      rw [← Real.exp_add, show -(Real.pi * r) + r * Real.pi = 0 by ring, Real.exp_zero]
    calc
      (Real.exp (Real.pi * r) + Real.exp (-(Real.pi * r))) / 2 * Real.exp (r * Real.pi)
        = (Real.exp (Real.pi * r) * Real.exp (r * Real.pi) +
            Real.exp (-(Real.pi * r)) * Real.exp (r * Real.pi)) / 2 := by ring
      _ = (1 + Real.exp (2 * r * Real.pi)) / 2 := by rw [h1, h2]; ring

/-- An explicit spectral estimate for the windowed Maass K transform on a fixed
positive compact window, in the range where the sharp order-parameter decay of
the kernel applies. -/
theorem norm_maassKTransform_le_of_three_mul {r a b : ℝ} (ha : 0 < a)
    (hb : 3 * b ≤ 2 * |r|) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassKTransform r φ a b‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))) * ∫ x in Icc a b, ‖φ x‖ / x := by
  let C : ℝ := 4 / Real.pi * Real.cosh (Real.pi * r)
  let P : ℝ := 24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)
  let K : ℝ := 2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) * P
  have hC0 : 0 ≤ C :=
    mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
      (Real.cosh_pos (Real.pi * r)).le
  have hint : IntegrableOn (fun x ↦ K * (‖φ x‖ / x)) (Icc a b) := by
    have hdiv : ContinuousOn (fun x : ℝ ↦ ‖φ x‖ / x) (Icc a b) :=
      hφ.norm.continuousOn.div continuousOn_id (fun x hx ↦ (ha.trans_le hx.1).ne')
    exact (continuousOn_const.mul hdiv).integrableOn_compact isCompact_Icc
  have hCexp : C * Real.exp (-|r| * Real.pi) =
      2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) := by
    have h := cosh_mul_exp_neg_abs r
    calc
      C * Real.exp (-|r| * Real.pi)
        = 4 / Real.pi * (Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi)) := by
            dsimp [C]
            ring
      _ = 4 / Real.pi * ((1 + Real.exp (-2 * |r| * Real.pi)) / 2) := by rw [h]
      _ = 2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) := by ring
  have hCK : C * Real.exp (-|r| * Real.pi) * P = K := by
    rw [hCexp]
  unfold maassKTransform
  change ‖C • ∫ x in Icc a b, besselKKernel r φ x‖ ≤ K * ∫ x in Icc a b, ‖φ x‖ / x
  rw [← integral_smul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hint
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hx0 : 0 < x := ha.trans_le hx.1
  have hxτ : 3 * x ≤ 2 * |r| := by linarith [hx.2, hb]
  have hK : |imaginaryOrderValue (2 * r) x| ≤ Real.exp (-|r| * Real.pi) * P :=
    BesselKSharp.abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half hx0 hxτ
  have hnorm : ‖C • besselKKernel r φ x‖ =
      C * |imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x := by
    unfold besselKKernel
    rw [norm_smul, Real.norm_of_nonneg hC0]
    have hval : ‖(imaginaryOrderValue (2 * r) x : ℂ)‖ = |imaginaryOrderValue (2 * r) x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hinv : ‖((x⁻¹ : ℝ) : ℂ)‖ = x⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    rw [norm_mul, norm_mul, hval, hinv]
    ring
  rw [hnorm]
  calc
    C * |imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x
      = (C * |imaginaryOrderValue (2 * r) x|) * (‖φ x‖ / x) := by ring
    _ ≤ (C * (Real.exp (-|r| * Real.pi) * P)) * (‖φ x‖ / x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC0)
          (div_nonneg (norm_nonneg _) hx0.le)
    _ = (C * Real.exp (-|r| * Real.pi) * P) * (‖φ x‖ / x) := by ring
    _ = K * (‖φ x‖ / x) := by rw [hCK]

end KuznetsovBesselTransforms
end GoldbachCircleToolkit
