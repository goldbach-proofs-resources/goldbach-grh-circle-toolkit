import GoldbachCircleToolkit.ModifiedBesselKKit
import Mathlib

/-!
# Exponential decay of the imaginary-order modified Bessel function

`ModifiedBesselKKit` defines the real integral model

  `K_{iτ}(x) = ∫ t in (0, ∞), Real.exp (-x * Real.cosh t) * Real.cos (τ * t)`

as `imaginaryOrderValue τ x`, and proves only estimates that are uniform in the
order parameter `τ`; its own docstring records that a later analytic file must
still prove the sharper decay estimates needed by Kuznetsov.  This module proves
an explicit exponential decay in `τ` for `0 < a < π/2` by shifting the
integration contour of the entire function

  `F(z) = Complex.exp (-x * Complex.cosh z + i τ z)`

from the real axis to the horizontal line with imaginary part `a`.  Whether
this is the form that Kuznetsov needs is not claimed here, and `a = π/2` is not
covered.

## Main result

For `0 < x`, `0 ≤ τ` and `0 < a < π/2`,

  `|imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * value 0 (x * Real.cos a)`

where `value 0 y = ∫ t in (0, ∞), Real.exp (-y * Real.cosh t)` is the order-zero
value.  The order-zero factor is finite because `0 < Real.cos a` under the stated
hypothesis on `a`.

## How the proof goes

The function `F` is entire.  Cauchy's theorem on the rectangle with corners
`-n`, `n`, `n + i a`, `-n + i a` (Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) gives, for every
`n : ℕ`,

  `∫_{-n}^{n} F(t) dt = ∫_{-n}^{n} F(s + i a) ds`
  `  + i ∫_0^a F(-n + i y) dy - i ∫_0^a F(n + i y) dy`.

On the two vertical sides the norm of the integrand is at most
`Real.exp (-x * Real.cosh n * Real.cos a)`, because `Real.cos y ≥ Real.cos a` for
`0 ≤ y ≤ a < π/2` and because `τ y ≥ 0`.  Both vertical integrals therefore tend
to `0` as `n → ∞`.  The two horizontal integrals tend to the corresponding
whole-line integrals by dominated convergence, with the integrable majorants
`Real.exp (-x * Real.cosh t)` and `Real.exp (-(x * Real.cos a) * Real.cosh s)`.
Hence

  `∫_{-∞}^{∞} F(t) dt = ∫_{-∞}^{∞} F(s + i a) ds`.

Taking norms on the right-hand side gives
`Real.exp (-τ * a) * ∫_{-∞}^{∞} Real.exp (-(x * Real.cos a) * Real.cosh s) ds`,
which is `2 * Real.exp (-τ * a) * value 0 (x * Real.cos a)`.  On the left-hand
side the real part is
`∫_{-∞}^{∞} Real.exp (-x * Real.cosh t) * Real.cos (τ * t) dt`, which is
`2 * imaginaryOrderValue τ x` because the integrand is even.  Dividing by `2`
gives the stated estimate.

## What this module does not do

It does not prove the Kuznetsov trace formula, the removable value at `r = 0`,
or either Kuznetsov identity.  It does not prove any estimate of
Deshouillers--Iwaniec, and it does not touch the hybrid large sieve.  The
estimate above is not claimed to be the exact form that any particular
application needs.  The hypothesis `a < π/2` is essential here: at `a = π/2` the
factor `value 0 (x * Real.cos a)` is not a convergent integral.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace GoldbachCircleToolkit
namespace BesselK

/-- The complex integrand whose restriction to the real axis has real part
`imaginaryOrderIntegrand τ x`. -/
noncomputable def contourIntegrand (τ x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cosh z + (τ : ℂ) * Complex.I * z)

theorem contourIntegrand_differentiable (τ x : ℝ) :
    Differentiable ℂ (contourIntegrand τ x) := by
  unfold contourIntegrand
  refine Complex.differentiable_exp.comp ?_
  refine Differentiable.add ?_ ?_
  · exact (differentiable_const (-(x : ℂ))).mul Complex.differentiable_cosh
  · exact ((differentiable_const (τ : ℂ)).mul (differentiable_const Complex.I)).mul
      differentiable_id

theorem norm_contourIntegrand (τ x : ℝ) (z : ℂ) :
    ‖contourIntegrand τ x z‖ =
      Real.exp (-(x : ℂ) * Complex.cosh z + (τ : ℂ) * Complex.I * z).re := by
  unfold contourIntegrand
  exact Complex.norm_exp _

private theorem cosh_add_I_eq (s θ : ℝ) :
    Complex.cosh ((s : ℂ) + (θ : ℂ) * Complex.I) =
      ((Real.cosh s * Real.cos θ : ℝ) : ℂ) +
        ((Real.sinh s * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private theorem I_mul_add_I_eq (τ s θ : ℝ) :
    (τ : ℂ) * Complex.I * ((s : ℂ) + (θ : ℂ) * Complex.I) =
      ((-(τ * θ) : ℝ) : ℂ) + ((τ * s : ℝ) : ℂ) * Complex.I := by
  have h1 : (τ : ℂ) * Complex.I * ((s : ℂ) + (θ : ℂ) * Complex.I) =
      (τ : ℂ) * Complex.I * (s : ℂ) +
        (τ : ℂ) * (Complex.I * Complex.I) * (θ : ℂ) := by ring
  have h2 : ((-(τ * θ) : ℝ) : ℂ) = -((τ : ℂ) * (θ : ℂ)) := by push_cast; ring
  have h3 : ((τ * s : ℝ) : ℂ) = (τ : ℂ) * (s : ℂ) := by push_cast; ring
  rw [h1, Complex.I_mul_I, h2, h3]
  ring

/-- On the horizontal line with imaginary part `θ` the modulus of the contour
integrand is exactly `Real.exp (-x * Real.cosh s * Real.cos θ - τ * θ)`. -/
theorem norm_contourIntegrand_add_I (τ x s θ : ℝ) :
    ‖contourIntegrand τ x ((s : ℂ) + (θ : ℂ) * Complex.I)‖ =
      Real.exp (-x * Real.cosh s * Real.cos θ - τ * θ) := by
  rw [norm_contourIntegrand, cosh_add_I_eq, I_mul_add_I_eq]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem norm_contourIntegrand_ofReal (τ x t : ℝ) :
    ‖contourIntegrand τ x (t : ℂ)‖ = Real.exp (-x * Real.cosh t) := by
  have h := norm_contourIntegrand_add_I τ x t 0
  have hz : ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (t : ℂ) := by simp
  rw [hz] at h
  simpa using h

theorem re_contourIntegrand_ofReal (τ x t : ℝ) :
    (contourIntegrand τ x (t : ℂ)).re = imaginaryOrderIntegrand τ x t := by
  have harg : (-(x : ℂ) * Complex.cosh (t : ℂ) + (τ : ℂ) * Complex.I * (t : ℂ)) =
      ((-x * Real.cosh t : ℝ) : ℂ) + ((τ * t : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cosh]
    push_cast
    ring
  have h : contourIntegrand τ x (t : ℂ) =
      ((Real.exp (-x * Real.cosh t) : ℝ) : ℂ) *
        Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) := by
    unfold contourIntegrand
    rw [harg, Complex.exp_add]
    rw [← Complex.ofReal_exp]
  have hre : (((Real.exp (-x * Real.cosh t) : ℝ) : ℂ) *
      Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)).re =
      Real.exp (-x * Real.cosh t) * Real.cos (τ * t) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  rw [h, imaginaryOrderIntegrand, hre]

/-- The order-zero kernel is integrable on the whole real line for every
positive argument. -/
theorem integrable_exp_neg_cosh {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => Real.exp (-y * Real.cosh t)) volume := by
  have hmajor : Integrable
      (fun t : ℝ => Real.exp (-y) * Real.exp (-(y / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < y / 2)).const_mul (Real.exp (-y))
  refine hmajor.mono' ?_ ?_
  · exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * Real.cosh t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h : y * (1 + t ^ 2 / 2) ≤ y * Real.cosh t :=
      mul_le_mul_of_nonneg_left (one_add_half_sq_le_cosh t) hy.le
    have h' : y + y * t ^ 2 / 2 ≤ y * Real.cosh t := by
      calc y + y * t ^ 2 / 2 = y * (1 + t ^ 2 / 2) := by ring
        _ ≤ y * Real.cosh t := h
    linarith

/-- For an even integrable function on the real line, the whole-line integral is
twice the integral over the positive half line. -/
theorem integral_univ_eq_two_mul_Ioi {g : ℝ → ℝ} (hg : Integrable g volume)
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have hunion : (Set.univ : Set ℝ) = Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]
    exact le_or_gt t 0
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_iff]
    intro t ht
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false] at ht ⊢
    linarith
  have hsplit : ∫ t : ℝ, g t =
      (∫ t in Set.Iic (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) := by
    have h : ∫ t in (Set.univ : Set ℝ), g t =
        ∫ t in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), g t := by rw [hunion]
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg.integrableOn
      hg.integrableOn] at h
    rw [MeasureTheory.setIntegral_univ] at h
    exact h
  have hIic : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ici (0 : ℝ), g t := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ici (0 : ℝ))
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext t
      simp
    rw [hpre] at h
    simp_rw [heven] at h
    exact h
  have hIci : ∫ t in Set.Ici (0 : ℝ), g t = ∫ t in Set.Ioi (0 : ℝ), g t :=
    (MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioi_ae_eq_Ici (a := (0 : ℝ)))).symm
  calc ∫ t : ℝ, g t
      = (∫ t in Set.Iic (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) := hsplit
    _ = (∫ t in Set.Ici (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) := by rw [hIic]
    _ = (∫ t in Set.Ioi (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) := by rw [hIci]
    _ = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by ring

/-- Symmetric interval integrals of a dominated continuous function converge to
its whole-line integral along `n : ℕ`. -/
private theorem tendsto_integral_Ioc {F : ℝ → ℂ} {B : ℝ → ℝ}
    (hF : Continuous F) (hB : Integrable B volume) (hB0 : ∀ t : ℝ, 0 ≤ B t)
    (hle : ∀ t : ℝ, ‖F t‖ ≤ B t) :
    Tendsto (fun n : ℕ => ∫ t : ℝ in (-(n : ℝ))..(n : ℝ), F t) atTop (𝓝 (∫ t : ℝ, F t)) := by
  let G : ℕ → ℝ → ℂ := fun n t => (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator F t
  have hG : ∀ n : ℕ, ∫ t : ℝ, G n t = ∫ t : ℝ in (-(n : ℝ))..(n : ℝ), F t := by
    intro n
    rw [intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg n))]
    exact MeasureTheory.integral_indicator measurableSet_Ioc
  have hdct : Tendsto (fun n : ℕ => ∫ t : ℝ, G n t) atTop (𝓝 (∫ t : ℝ, F t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence B ?_ hB ?_ ?_
    · intro n
      exact (hF.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
      · simp [G, ht, hle t]
      · simp [G, ht, hB0 t]
    · refine Filter.Eventually.of_forall fun t => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |t| + 1)] with n hn
      have hn' : |t| < (n : ℝ) := by
        have h1 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
        have h2 : ((Nat.ceil |t| + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at h2
        linarith
      have hmem : t ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) :=
        ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn'.le⟩
      simp [G, hmem]
  have hfun : (fun n : ℕ => ∫ t : ℝ, G n t) =
      (fun n : ℕ => ∫ t : ℝ in (-(n : ℝ))..(n : ℝ), F t) := funext hG
  rw [hfun] at hdct
  exact hdct

/-- Cauchy's theorem on the rectangle with corners `-n`, `n`, `n + i a`,
`-n + i a`. -/
private theorem rectangle_identity (τ x a : ℝ) (n : ℕ) :
    (∫ t : ℝ in (-(n : ℝ))..(n : ℝ), contourIntegrand τ x (t : ℂ)) =
      (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
          contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          contourIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          contourIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (contourIntegrand τ x) (⟨-(n : ℝ), 0⟩ : ℂ) (⟨(n : ℝ), a⟩ : ℂ)
    (contourIntegrand_differentiable τ x).differentiableOn
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg] at h
  linear_combination h

private theorem norm_vertical_le {τ x a n y : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ a) :
    ‖contourIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-x * Real.cosh n * Real.cos a) := by
  rw [norm_contourIntegrand_add_I]
  apply Real.exp_le_exp.mpr
  have hcos : Real.cos a ≤ Real.cos y :=
    Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]) hy1
  have h1 : x * Real.cosh n * Real.cos a ≤ x * Real.cosh n * Real.cos y :=
    mul_le_mul_of_nonneg_left hcos (mul_nonneg hx.le (Real.cosh_pos n).le)
  have h2 : 0 ≤ τ * y := mul_nonneg hτ hy0
  linarith

private theorem norm_vertical_integral_le {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) (n : ℝ) :
    ‖∫ y : ℝ in (0 : ℝ)..a, contourIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-x * Real.cosh n * Real.cos a) * a := by
  have h : ‖∫ y : ℝ in (0 : ℝ)..a, contourIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-x * Real.cosh n * Real.cos a) * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro y hy
    rw [Set.uIoc_of_le ha0.le] at hy
    exact norm_vertical_le hx hτ ha0 ha1 hy.1.le hy.2
  have habs : |a - 0| = a := by rw [sub_zero, abs_of_pos ha0]
  rwa [habs] at h

private theorem tendsto_cosh_nat :
    Tendsto (fun n : ℕ => Real.cosh (n : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h := one_add_half_sq_le_cosh (n : ℝ)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

private theorem tendsto_vertical {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ => Real.cosh (c n)) atTop atTop) :
    Tendsto (fun n : ℕ => ∫ y : ℝ in (0 : ℝ)..a,
      contourIntegrand τ x (((c n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hpos : 0 < x * Real.cos a :=
    mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩)
  have h1 : Tendsto (fun n : ℕ => (x * Real.cos a) * Real.cosh (c n)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hpos hc
  have hcosh : Tendsto (fun n : ℕ => x * Real.cosh (c n) * Real.cos a) atTop atTop := by
    refine h1.congr fun n => ?_
    ring
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(x * Real.cosh (c n) * Real.cos a)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hcosh
  have hexp : Tendsto (fun n : ℕ => Real.exp (-x * Real.cosh (c n) * Real.cos a))
      atTop (𝓝 0) := by
    refine hexp0.congr fun n => ?_
    congr 1
    ring
  have hzero : Tendsto (fun n : ℕ => Real.exp (-x * Real.cosh (c n) * Real.cos a) * a)
      atTop (𝓝 0) := by
    simpa using hexp.mul_const a
  refine squeeze_zero_norm (fun n => ?_) hzero
  exact norm_vertical_integral_le hx hτ ha0 ha1 (c n)

/-- Exponential decay of the imaginary-order modified Bessel function in its
order parameter, obtained by a horizontal contour shift.  For `0 < x`,
`0 ≤ τ` and `0 < a < π/2`,

  `|K_{iτ}(x)| ≤ Real.exp (-τ * a) * K_0(x * Real.cos a)`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_mul_value_zero
    {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ) (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    |imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * value 0 (x * Real.cos a) := by
  have hpos : 0 < x * Real.cos a :=
    mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩)
  have hcont : Continuous (fun t : ℝ => contourIntegrand τ x (t : ℂ)) :=
    (contourIntegrand_differentiable τ x).continuous.comp Complex.continuous_ofReal
  have hcont' :
      Continuous (fun s : ℝ => contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) :=
    (contourIntegrand_differentiable τ x).continuous.comp
      (by fun_prop : Continuous (fun s : ℝ => (s : ℂ) + (a : ℂ) * Complex.I))
  have hbound' : ∀ s : ℝ,
      ‖contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ ≤
        Real.exp (-(x * Real.cos a) * Real.cosh s) := by
    intro s
    rw [norm_contourIntegrand_add_I]
    apply Real.exp_le_exp.mpr
    have h3 : -(x * Real.cos a) * Real.cosh s = -x * Real.cosh s * Real.cos a := by ring
    rw [h3]
    have h2 : 0 ≤ τ * a := mul_nonneg hτ ha0.le
    linarith
  have hA : Tendsto (fun n : ℕ => ∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
      contourIntegrand τ x (t : ℂ)) atTop (𝓝 (∫ t : ℝ, contourIntegrand τ x (t : ℂ))) :=
    tendsto_integral_Ioc hcont (integrable_exp_neg_cosh hx) (fun _ => (Real.exp_pos _).le)
      (fun t => by rw [norm_contourIntegrand_ofReal])
  have hB : Tendsto (fun n : ℕ => ∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
      contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) atTop
      (𝓝 (∫ s : ℝ, contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I))) :=
    tendsto_integral_Ioc hcont' (integrable_exp_neg_cosh hpos) (fun _ => (Real.exp_pos _).le)
      hbound'
  have hV1 : Tendsto (fun n : ℕ => ∫ y : ℝ in (0 : ℝ)..a,
      contourIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
    tendsto_vertical hx hτ ha0 ha1 tendsto_cosh_nat
  have hV2 : Tendsto (fun n : ℕ => ∫ y : ℝ in (0 : ℝ)..a,
      contourIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine tendsto_vertical (c := fun n : ℕ => -(n : ℝ)) hx hτ ha0 ha1 ?_
    exact tendsto_cosh_nat.congr fun n => (Real.cosh_neg (n : ℝ)).symm
  have hcomb : Tendsto (fun n : ℕ =>
      (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
          contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          contourIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          contourIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (∫ s : ℝ, contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I))) := by
    simpa using (hB.sub (hV1.const_mul Complex.I)).add (hV2.const_mul Complex.I)
  have hshift : (∫ t : ℝ, contourIntegrand τ x (t : ℂ)) =
      (∫ s : ℝ, contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) := by
    have hA' : Tendsto (fun n : ℕ =>
        (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
            contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
            contourIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
            contourIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I))) atTop
        (𝓝 (∫ t : ℝ, contourIntegrand τ x (t : ℂ))) :=
      hA.congr fun n => rectangle_identity τ x a n
    exact tendsto_nhds_unique hA' hcomb
  have hintA : Integrable (fun t : ℝ => contourIntegrand τ x (t : ℂ)) volume := by
    refine (integrable_exp_neg_cosh hx).mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_contourIntegrand_ofReal]
  have hnorm : ‖∫ s : ℝ, contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ ≤
      Real.exp (-τ * a) * (2 * value 0 (x * Real.cos a)) := by
    have h1 : ‖∫ s : ℝ, contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ ≤
        ∫ s : ℝ, ‖contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ :=
      MeasureTheory.norm_integral_le_integral_norm
        (fun s : ℝ => contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I))
    have h2 : ∫ s : ℝ, ‖contourIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ =
        ∫ s : ℝ, Real.exp (-x * Real.cosh s * Real.cos a - τ * a) :=
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun s => norm_contourIntegrand_add_I τ x s a)
    have h3 : ∫ s : ℝ, Real.exp (-x * Real.cosh s * Real.cos a - τ * a) =
        Real.exp (-τ * a) * ∫ s : ℝ, Real.exp (-(x * Real.cos a) * Real.cosh s) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      show Real.exp (-x * Real.cosh s * Real.cos a - τ * a) =
        Real.exp (-τ * a) * Real.exp (-(x * Real.cos a) * Real.cosh s)
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : ∫ s : ℝ, Real.exp (-(x * Real.cos a) * Real.cosh s) =
        2 * value 0 (x * Real.cos a) := by
      have heven : ∀ t : ℝ, Real.exp (-(x * Real.cos a) * Real.cosh (-t)) =
          Real.exp (-(x * Real.cos a) * Real.cosh t) := fun t => by rw [Real.cosh_neg]
      rw [integral_univ_eq_two_mul_Ioi (integrable_exp_neg_cosh hpos) heven]
      simp [value, integrand]
    rw [h2, h3, h4] at h1
    exact h1
  have hre : (∫ t : ℝ, contourIntegrand τ x (t : ℂ)).re = 2 * imaginaryOrderValue τ x := by
    have hre1 : (∫ t : ℝ, contourIntegrand τ x (t : ℂ)).re =
        ∫ t : ℝ, (contourIntegrand τ x (t : ℂ)).re := by
      simpa only [Complex.reCLM_apply] using
        (Complex.reCLM.integral_comp_comm hintA).symm
    have hfun : (fun t : ℝ => (contourIntegrand τ x (t : ℂ)).re) =
        imaginaryOrderIntegrand τ x := by
      funext t
      exact re_contourIntegrand_ofReal τ x t
    rw [hre1, hfun]
    have heven : ∀ t : ℝ, imaginaryOrderIntegrand τ x (-t) = imaginaryOrderIntegrand τ x t := by
      intro t
      simp [imaginaryOrderIntegrand, Real.cos_neg, Real.cosh_neg]
    have hint : Integrable (imaginaryOrderIntegrand τ x) volume := by
      refine (integrable_exp_neg_cosh hx).mono' ?_ ?_
      · exact (by unfold imaginaryOrderIntegrand; fun_prop :
          Continuous (imaginaryOrderIntegrand τ x)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [Real.norm_eq_abs]
        exact abs_imaginaryOrderIntegrand_le τ x t
    rw [integral_univ_eq_two_mul_Ioi hint heven]
    rfl
  have h2 : 2 * |imaginaryOrderValue τ x| ≤
      Real.exp (-τ * a) * (2 * value 0 (x * Real.cos a)) := by
    have h1 : |(∫ t : ℝ, contourIntegrand τ x (t : ℂ)).re| ≤
        ‖∫ t : ℝ, contourIntegrand τ x (t : ℂ)‖ := Complex.abs_re_le_norm _
    rw [hre, hshift] at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1.trans hnorm
  have h4 : Real.exp (-τ * a) * (2 * value 0 (x * Real.cos a)) =
      2 * (Real.exp (-τ * a) * value 0 (x * Real.cos a)) := by ring
  linarith

/-- The same estimate for every real order parameter, using the evenness of
`imaginaryOrderValue` in `τ`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero
    {τ x a : ℝ} (hx : 0 < x) (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    |imaginaryOrderValue τ x| ≤ Real.exp (-|τ| * a) * value 0 (x * Real.cos a) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact abs_imaginaryOrderValue_le_exp_neg_mul_value_zero hx hτ ha0 ha1
  · rw [abs_of_neg hτ, ← imaginaryOrderValue_neg_order]
    exact abs_imaginaryOrderValue_le_exp_neg_mul_value_zero hx (neg_nonneg.mpr hτ.le) ha0 ha1

end BesselK
end GoldbachCircleToolkit
