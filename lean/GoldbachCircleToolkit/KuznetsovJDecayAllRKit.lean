import GoldbachCircleToolkit.KuznetsovJDecayKit

set_option maxHeartbeats 1000000

public section

open Complex MeasureTheory Set

namespace GoldbachCircleToolkit

namespace BesselJDecayAllR

/-!
# The Maass `J` decay for every positive spectral parameter

`KuznetsovJDecayKit` proves the pointwise estimate
`norm_besselJ_maass_difference_div_sinh_le` and the compact-window transform estimate
`norm_maassJTransform_le_div_sqrt_spectral` under the hypothesis `1 ≤ r`, and the design
note `docs/BESSEL_KUZNETSOV_DI.md` records that neither of those two estimates covers
`0 < r < 1`.

This file removes that hypothesis. The two public estimates below hold for every `0 < r`,
and they keep the exact factor `√(cosh (π r) / (π r · sinh (π r)))` where
`KuznetsovJDecayKit` states the simplified one `√(2 / (π r))`. On `1 ≤ r` the two compare
as `cosh (π r) / (π r · sinh (π r)) ≤ 2 / (π r)`, because `cosh s ≤ 2 · sinh s` for
`s ≥ 1`; the estimate below is therefore the stronger of the two there, and it implies the
upstream one.

## What this file does not contain

Nothing here removes the restriction `0 < a` on the window: the Maass kernel carries the
factor `x⁻¹`, and windows meeting `0` are a separate question. This file also proves no
Kuznetsov identity, no removable value at `r = 0`, and no trace formula.
-/

open GoldbachCircleToolkit.BesselJ

/-- The single Bessel term of the Maass kernel, with the normalization
`1 / sinh (π r)`, for either sign of the imaginary order, for every `0 < r` and `0 < x`.
`KuznetsovJDecayKit` carries a private helper with the same hypotheses and the same
conclusion; it is private there, so it cannot be used from this module and is re-proved
here under a distinct name. -/
private theorem norm_besselJ_two_mul_imaginary_div_sinh_le_all_r {r x : ℝ}
    (negativeOrder : Bool)
    (hr : 0 < r) (hx : 0 < x) :
    ‖besselJ ((if negativeOrder then -(2 * r) else 2 * r : ℝ) * I) (x : ℂ)‖ /
      Real.sinh (Real.pi * r) ≤
      Real.exp ((x / 2) ^ 2) *
        √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) := by
  let s := Real.pi * r
  let t := if negativeOrder then -(2 * r) else 2 * r
  let g := ‖Gamma (1 + (t : ℂ) * I)‖
  let b := ‖besselJ ((t : ℂ) * I) (x : ℂ)‖
  let e := Real.exp ((x / 2) ^ 2)
  have hs : 0 < s := mul_pos Real.pi_pos hr
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hch : 0 < Real.cosh s := Real.cosh_pos _
  have hg0 : 0 < g := by
    apply norm_pos_iff.mpr
    apply Gamma_ne_zero_of_re_pos
    simp
  have hg : g ^ 2 = s / (Real.sinh s * Real.cosh s) := by
    have ht : t ≠ 0 := by
      cases negativeOrder <;> simp [t, hr.ne']
    have h := sq_norm_Gamma_one_add_imaginary t ht
    have hg' : g ^ 2 = Real.pi * (2 * r) / Real.sinh (Real.pi * (2 * r)) := by
      cases negativeOrder <;> simpa [g, t, mul_neg, Real.sinh_neg] using h
    rw [show Real.pi * (2 * r) = 2 * s by dsimp [s]; ring, Real.sinh_two_mul] at hg'
    rw [hg']
    field_simp [hsh.ne', hch.ne']
  have hq : (1 / (g * Real.sinh s)) ^ 2 = Real.cosh s / (s * Real.sinh s) := by
    rw [div_pow, one_pow, mul_pow, hg]
    field_simp [hs.ne', hsh.ne', hch.ne']
  have hsqrt : √(Real.cosh s / (s * Real.sinh s)) = 1 / (g * Real.sinh s) := by
    rw [← hq, Real.sqrt_sq (by positivity)]
  have hb : b * g ≤ e := norm_besselJ_imaginary_mul_norm_Gamma_le_exp t x hx
  change b / Real.sinh s ≤ e * _
  rw [hsqrt, ← div_div, ← mul_div_assoc, mul_one_div]
  apply div_le_div_of_nonneg_right _ hsh.le
  exact (le_div_iff₀ hg0).mpr hb

/-- The two Bessel terms of the Maass kernel, with the normalization
`1 / (2 * sinh (π r))`, for every positive spectral parameter `r` and every positive
argument `x`. This is `KuznetsovJDecayKit.norm_besselJ_maass_difference_div_sinh_le`
without the hypothesis `1 ≤ r` and with the exact factor instead of `√(2 / (π r))`. -/
theorem norm_besselJ_maass_difference_div_sinh_le_all_r {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) :
    ‖besselJ ((2 * r : ℝ) * I) (x : ℂ) - besselJ ((-(2 * r) : ℝ) * I) (x : ℂ)‖ /
      (2 * Real.sinh (Real.pi * r)) ≤
      Real.exp ((x / 2) ^ 2) *
        √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) := by
  let s := Real.pi * r
  have hs : 0 < s := mul_pos Real.pi_pos hr
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hp := norm_besselJ_two_mul_imaginary_div_sinh_le_all_r false hr hx
  have hm := norm_besselJ_two_mul_imaginary_div_sinh_le_all_r true hr hx
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  simp only [↓reduceIte] at hm
  calc
    _ ≤ (‖besselJ ((2 * r : ℝ) * I) (x : ℂ)‖ +
          ‖besselJ ((-(2 * r) : ℝ) * I) (x : ℂ)‖) / (2 * Real.sinh s) :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ ≤ Real.exp ((x / 2) ^ 2) * √(Real.cosh s / (s * Real.sinh s)) := by
      rw [show 2 * Real.sinh s = Real.sinh s * 2 by ring, ← div_div, add_div]
      exact (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by linarith [add_le_add hp hm])

end BesselJDecayAllR

namespace KuznetsovBesselTransforms

open BesselJDecayAllR

/-- An explicit spectral estimate on each fixed positive compact window for the Maass `J`
transform with the Deshouillers–Iwaniec normalization, for every positive spectral
parameter `r`. This is `KuznetsovJDecayKit.norm_maassJTransform_le_div_sqrt_spectral`
without the hypothesis `1 ≤ r` and with the exact factor instead of `√(2 / (π r))`. -/
theorem norm_maassJTransform_le_spectral_all_r {r a b : ℝ} (hr : 0 < r) (hr0 : r ≠ 0)
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassJTransform r hr0 φ a b‖ ≤
      (Real.pi * Real.exp ((b / 2) ^ 2) *
        √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) / a) *
        ∫ x in Icc a b, ‖φ x‖ := by
  let C := Real.pi * Real.exp ((b / 2) ^ 2) *
    √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) / a
  let D := Real.pi / Real.sinh (Real.pi * r)
  have hD : 0 ≤ D := by
    apply div_nonneg Real.pi_pos.le
    exact (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hr)).le
  have hφC : IntegrableOn (fun x ↦ C * ‖φ x‖) (Icc a b) :=
    (continuous_const.mul hφ.norm).continuousOn.integrableOn_compact isCompact_Icc
  unfold maassJTransform
  change ‖D • ∫ x in Icc a b, maassJKernel r φ x‖ ≤ _
  rw [← integral_smul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hφC
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hx0 := ha.trans_le hx.1
  have hsh : 0 < Real.sinh (Real.pi * r) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hr)
  let Jp := Complex.besselJ ((↑(2 * r) : ℂ) * Complex.I) (x : ℂ)
  let Jm := Complex.besselJ ((↑(-(2 * r)) : ℂ) * Complex.I) (x : ℂ)
  have hK : ‖D • maassJKernel r φ x‖ =
      Real.pi * (‖Jp - Jm‖ / (2 * Real.sinh (Real.pi * r))) * ‖φ x‖ / x := by
    have hp : (2 : ℂ) * Complex.I * r = (↑(2 * r) : ℂ) * Complex.I := by push_cast; ring
    have hm : (-2 : ℂ) * Complex.I * r = (↑(-(2 * r)) : ℂ) * Complex.I := by push_cast; ring
    unfold maassJKernel
    rw [hp, hm, norm_smul, Real.norm_of_nonneg hD]
    simp only [Jp, Jm, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hx0.le]
    dsimp [D]
    ring
  have hJ : ‖Jp - Jm‖ / (2 * Real.sinh (Real.pi * r)) ≤
      Real.exp ((b / 2) ^ 2) *
        √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) := by
    refine (BesselJDecayAllR.norm_besselJ_maass_difference_div_sinh_le_all_r hr hx0).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith [hx.2, hx0, sq_nonneg (b - x)])
  rw [hK]
  calc
    _ ≤ Real.pi * (Real.exp ((b / 2) ^ 2) *
          √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r)))) *
          ‖φ x‖ / x := by
      gcongr
    _ ≤ C * ‖φ x‖ := by
      dsimp [C]
      rw [div_mul_eq_mul_div, ← mul_assoc Real.pi]
      apply div_le_div_of_nonneg_left _ ha hx.1
      positivity

end KuznetsovBesselTransforms

end GoldbachCircleToolkit
