import GoldbachCircleToolkit.ModifiedBesselKKit
import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit
import Mathlib

/-!
# Sharp order-parameter decay of the imaginary-order modified Bessel function

`ModifiedBesselKKit` defines the real integral model

  `K_{iτ}(x) = ∫ t in (0, ∞), Real.exp (-x * Real.cosh t) * Real.cos (τ * t)`

as `imaginaryOrderValue τ x`, and proves only estimates that are uniform in the
order parameter `τ`.  This module proves the sharp decay in `τ`: for `0 < x` and
`3 * x ≤ |τ|`,

  `|imaginaryOrderValue τ x| ≤ Real.exp (-|τ| * Real.pi / 2) * (24 / Real.sqrt |τ| + 15 / |τ|)`

together with the specialization to `τ = 2 * r` that matches the `K` kernel of
the continuous spectrum, for `3 * x ≤ 2 * |r|`:

  `|imaginaryOrderValue (2 * r) x| ≤ Real.exp (-|r| * Real.pi) *
    (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))`

The `τ ≥ 0` form with `3 * x ≤ τ` is proved as an internal lemma.

## How the proof goes

Let `F(z) = Complex.exp (-x * Complex.cosh z + i τ z)`, which is entire.  For
`0 < a < π/2`, Cauchy's theorem on the rectangle with corners `-n`, `n`,
`n + i a`, `-n + i a` and the vanishing of the two vertical sides give

  `∫_{-∞}^{∞} F(t) dt = ∫_{-∞}^{∞} F(s + i a) ds`.

The real part of the left-hand side is `2 * imaginaryOrderValue τ x`, because
the real part of the integrand is even.  On the shifted line the integrand is
`Real.exp (-τ * a)` times the damped oscillatory function `A(s) exp(i φ(s))`
with

  `A(s) = Real.exp (-x * Real.cos a * Real.cosh s)`,
  `φ(s) = τ * s - x * Real.sin a * Real.sinh s`,
  `φ'(s) = τ - x * Real.sin a * Real.cosh s`,
  `φ''(s) = -x * Real.sin a * Real.sinh s`.

Writing `β = Real.sin a` and `γ = Real.cos a`, and cutting the positive half
line at `sStar = Real.arsinh (τ / (4 * (x * β)))` and
`SCut = Real.arsinh (2 * τ / (x * β))`, the van der Corput estimates of
`OscillatoryIntegralSmoothingKit` give, uniformly in `a`,

  `‖∫_0^M A(s) exp(i φ(s)) ds‖ ≤ 24 / Real.sqrt τ + 15 / τ`   for `SCut ≤ M`.

The conjugation symmetry `f(-s) = starRingEnd ℂ (f s)` doubles this estimate on
the whole line, and the limit of symmetric interval integrals turns it into a
whole-line bound.  Finally `a` is sent to `π/2`, which is allowed because the
constant does not depend on `a`.

## What this module does not do

It does not prove the Kuznetsov trace formula, the removable value at `r = 0`,
either Kuznetsov identity, any estimate of Deshouillers--Iwaniec, or any step of
the hybrid large sieve.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace GoldbachCircleToolkit
namespace BesselKSharp

open BesselK

/-- The entire integrand whose restriction to the real axis has real part
`imaginaryOrderIntegrand τ x`. -/
private noncomputable def sharpIntegrand (τ x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cosh z + (τ : ℂ) * Complex.I * z)

/-- The damped oscillatory integrand on the shifted line, with `β` the sine and
`γ` the cosine of the shift angle. -/
private noncomputable def oscIntegrand (τ x β γ : ℝ) (s : ℝ) : ℂ :=
  (Real.exp (-x * γ * Real.cosh s) : ℂ) *
    Complex.exp (((τ * s - x * β * Real.sinh s : ℝ) : ℂ) * Complex.I)

private theorem sharpIntegrand_differentiable (τ x : ℝ) :
    Differentiable ℂ (sharpIntegrand τ x) := by
  unfold sharpIntegrand
  refine Complex.differentiable_exp.comp ?_
  refine Differentiable.add ?_ ?_
  · exact (differentiable_const (-(x : ℂ))).mul Complex.differentiable_cosh
  · exact ((differentiable_const (τ : ℂ)).mul (differentiable_const Complex.I)).mul
      differentiable_id

private theorem norm_sharpIntegrand (τ x : ℝ) (z : ℂ) :
    ‖sharpIntegrand τ x z‖ =
      Real.exp ((-(x : ℂ) * Complex.cosh z + (τ : ℂ) * Complex.I * z).re) := by
  unfold sharpIntegrand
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

private theorem norm_sharpIntegrand_add_I (τ x s θ : ℝ) :
    ‖sharpIntegrand τ x ((s : ℂ) + (θ : ℂ) * Complex.I)‖ =
      Real.exp (-x * Real.cosh s * Real.cos θ - τ * θ) := by
  rw [norm_sharpIntegrand, cosh_add_I_eq, I_mul_add_I_eq]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem norm_sharpIntegrand_ofReal (τ x t : ℝ) :
    ‖sharpIntegrand τ x (t : ℂ)‖ = Real.exp (-x * Real.cosh t) := by
  have h := norm_sharpIntegrand_add_I τ x t 0
  have hz : ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (t : ℂ) := by simp
  rw [hz] at h
  simpa using h

private theorem re_sharpIntegrand_ofReal (τ x t : ℝ) :
    (sharpIntegrand τ x (t : ℂ)).re = imaginaryOrderIntegrand τ x t := by
  have harg : (-(x : ℂ) * Complex.cosh (t : ℂ) + (τ : ℂ) * Complex.I * (t : ℂ)) =
      ((-x * Real.cosh t : ℝ) : ℂ) + ((τ * t : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cosh]
    push_cast
    ring
  have h : sharpIntegrand τ x (t : ℂ) =
      ((Real.exp (-x * Real.cosh t) : ℝ) : ℂ) *
        Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) := by
    unfold sharpIntegrand
    rw [harg, Complex.exp_add]
    rw [← Complex.ofReal_exp]
  have hre : (((Real.exp (-x * Real.cosh t) : ℝ) : ℂ) *
      Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)).re =
      Real.exp (-x * Real.cosh t) * Real.cos (τ * t) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  rw [h, imaginaryOrderIntegrand, hre]

private theorem integrable_exp_neg_cosh {y : ℝ} (hy : 0 < y) :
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

private theorem integral_univ_eq_two_mul_Ioi {g : ℝ → ℝ} (hg : Integrable g volume)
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

private theorem rectangle_identity (τ x a : ℝ) (n : ℕ) :
    (∫ t : ℝ in (-(n : ℝ))..(n : ℝ), sharpIntegrand τ x (t : ℂ)) =
      (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
          sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (sharpIntegrand τ x) (⟨-(n : ℝ), 0⟩ : ℂ) (⟨(n : ℝ), a⟩ : ℂ)
    (sharpIntegrand_differentiable τ x).differentiableOn
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg] at h
  linear_combination h

private theorem norm_vertical_le {τ x a n y : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ a) :
    ‖sharpIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-x * Real.cosh n * Real.cos a) := by
  rw [norm_sharpIntegrand_add_I]
  apply Real.exp_le_exp.mpr
  have hcos : Real.cos a ≤ Real.cos y :=
    Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]) hy1
  have h1 : x * Real.cosh n * Real.cos a ≤ x * Real.cosh n * Real.cos y :=
    mul_le_mul_of_nonneg_left hcos (mul_nonneg hx.le (Real.cosh_pos n).le)
  have h2 : 0 ≤ τ * y := mul_nonneg hτ hy0
  linarith

private theorem norm_vertical_integral_le {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) (n : ℝ) :
    ‖∫ y : ℝ in (0 : ℝ)..a, sharpIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-x * Real.cosh n * Real.cos a) * a := by
  have h : ‖∫ y : ℝ in (0 : ℝ)..a, sharpIntegrand τ x ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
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
      sharpIntegrand τ x (((c n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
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

private theorem integral_sharpIntegrand_shift {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    (∫ t : ℝ, sharpIntegrand τ x (t : ℂ)) =
      (∫ s : ℝ, sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) := by
  have hpos : 0 < x * Real.cos a :=
    mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩)
  have hcont : Continuous (fun t : ℝ => sharpIntegrand τ x (t : ℂ)) :=
    (sharpIntegrand_differentiable τ x).continuous.comp Complex.continuous_ofReal
  have hcont' :
      Continuous (fun s : ℝ => sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) :=
    (sharpIntegrand_differentiable τ x).continuous.comp
      (by fun_prop : Continuous (fun s : ℝ => (s : ℂ) + (a : ℂ) * Complex.I))
  have hbound' : ∀ s : ℝ,
      ‖sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ ≤
        Real.exp (-(x * Real.cos a) * Real.cosh s) := by
    intro s
    rw [norm_sharpIntegrand_add_I]
    apply Real.exp_le_exp.mpr
    have h3 : -(x * Real.cos a) * Real.cosh s = -x * Real.cosh s * Real.cos a := by ring
    rw [h3]
    have h2 : 0 ≤ τ * a := mul_nonneg hτ ha0.le
    linarith
  have hA : Tendsto (fun n : ℕ => ∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
      sharpIntegrand τ x (t : ℂ)) atTop (𝓝 (∫ t : ℝ, sharpIntegrand τ x (t : ℂ))) :=
    tendsto_integral_Ioc hcont (integrable_exp_neg_cosh hx) (fun _ => (Real.exp_pos _).le)
      (fun t => by rw [norm_sharpIntegrand_ofReal])
  have hB : Tendsto (fun n : ℕ => ∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
      sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) atTop
      (𝓝 (∫ s : ℝ, sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I))) :=
    tendsto_integral_Ioc hcont' (integrable_exp_neg_cosh hpos) (fun _ => (Real.exp_pos _).le)
      hbound'
  have hV1 : Tendsto (fun n : ℕ => ∫ y : ℝ in (0 : ℝ)..a,
      sharpIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
    tendsto_vertical hx hτ ha0 ha1 tendsto_cosh_nat
  have hV2 : Tendsto (fun n : ℕ => ∫ y : ℝ in (0 : ℝ)..a,
      sharpIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine tendsto_vertical (c := fun n : ℕ => -(n : ℝ)) hx hτ ha0 ha1 ?_
    exact tendsto_cosh_nat.congr fun n => (Real.cosh_neg (n : ℝ)).symm
  have hcomb : Tendsto (fun n : ℕ =>
      (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
          sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (∫ s : ℝ, sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I))) := by
    simpa using (hB.sub (hV1.const_mul Complex.I)).add (hV2.const_mul Complex.I)
  have hA' : Tendsto (fun n : ℕ =>
      (∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
          sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..a,
          sharpIntegrand τ x (((-(n : ℝ)) : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (∫ t : ℝ, sharpIntegrand τ x (t : ℂ))) :=
    hA.congr fun n => rectangle_identity τ x a n
  exact tendsto_nhds_unique hA' hcomb

private theorem re_integral_sharpIntegrand {τ x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, sharpIntegrand τ x (t : ℂ)).re = 2 * imaginaryOrderValue τ x := by
  have hintA : Integrable (fun t : ℝ => sharpIntegrand τ x (t : ℂ)) volume := by
    refine (integrable_exp_neg_cosh hx).mono' ?_ ?_
    · exact ((sharpIntegrand_differentiable τ x).continuous.comp
        Complex.continuous_ofReal).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [norm_sharpIntegrand_ofReal]
  have hre1 : (∫ t : ℝ, sharpIntegrand τ x (t : ℂ)).re =
      ∫ t : ℝ, (sharpIntegrand τ x (t : ℂ)).re := by
    simpa only [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm hintA).symm
  have hfun : (fun t : ℝ => (sharpIntegrand τ x (t : ℂ)).re) =
      imaginaryOrderIntegrand τ x := by
    funext t
    exact re_sharpIntegrand_ofReal τ x t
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

private theorem sharpIntegrand_add_I_eq (τ x s a : ℝ) :
    sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I) =
      (Real.exp (-τ * a) : ℂ) * oscIntegrand τ x (Real.sin a) (Real.cos a) s := by
  unfold sharpIntegrand
  rw [cosh_add_I_eq, I_mul_add_I_eq]
  have harg : -(x : ℂ) * (((Real.cosh s * Real.cos a : ℝ) : ℂ) +
        ((Real.sinh s * Real.sin a : ℝ) : ℂ) * Complex.I) +
      (((-(τ * a) : ℝ) : ℂ) + ((τ * s : ℝ) : ℂ) * Complex.I) =
      (((-x * Real.cos a * Real.cosh s - τ * a : ℝ) : ℂ) +
        ((τ * s - x * Real.sin a * Real.sinh s : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  have hexp : Real.exp (-x * Real.cos a * Real.cosh s - τ * a) =
      Real.exp (-τ * a) * Real.exp (-x * Real.cos a * Real.cosh s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  unfold oscIntegrand
  push_cast
  ring

private theorem mul_sqrt_le_half {c τ : ℝ} (hc : 0 < c) (h : c ≤ τ / 3) (hτ : 0 < τ) :
    c * Real.sqrt (1 + (τ / (4 * c)) ^ 2) ≤ τ / 2 := by
  have hu : 3 / 4 ≤ τ / (4 * c) := by
    have hkey : 3 * (4 * c) ≤ τ * 4 := by linarith
    exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr hkey
  have huu : (3 / 4 : ℝ) * (3 / 4) ≤ (τ / (4 * c)) * (τ / (4 * c)) :=
    mul_le_mul hu hu (by positivity) (by positivity)
  have hsq : 1 + (τ / (4 * c)) ^ 2 ≤ (2 * (τ / (4 * c))) ^ 2 := by
    have h1 : (τ / (4 * c)) ^ 2 = (τ / (4 * c)) * (τ / (4 * c)) := sq _
    have h2 : (2 * (τ / (4 * c))) ^ 2 = 4 * ((τ / (4 * c)) * (τ / (4 * c))) := by ring
    rw [h1, h2]
    linarith
  have hsqrt : Real.sqrt (1 + (τ / (4 * c)) ^ 2) ≤ 2 * (τ / (4 * c)) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  calc c * Real.sqrt (1 + (τ / (4 * c)) ^ 2)
      ≤ c * (2 * (τ / (4 * c))) := mul_le_mul_of_nonneg_left hsqrt hc.le
    _ = τ / 2 := by field_simp [hc.ne']; ring

private theorem two_mul_le_mul_sqrt {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    2 * τ ≤ c * Real.sqrt (1 + (2 * τ / c) ^ 2) := by
  have h1 : c ^ 2 * (1 + (2 * τ / c) ^ 2) = c ^ 2 + 4 * τ ^ 2 := by
    field_simp [hc.ne']
    ring
  have h2 : c * Real.sqrt (1 + (2 * τ / c) ^ 2) = Real.sqrt (c ^ 2 + 4 * τ ^ 2) := by
    rw [← h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  have h3 : (2 * τ) ^ 2 ≤ c ^ 2 + 4 * τ ^ 2 := by
    have h4 : (2 * τ) ^ 2 = 4 * τ ^ 2 := by ring
    linarith [sq_nonneg c]
  have h4 : Real.sqrt ((2 * τ) ^ 2) ≤ Real.sqrt (c ^ 2 + 4 * τ ^ 2) := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq (by positivity)] at h4
  linarith

private theorem five_div_half_eq (τ : ℝ) : 5 / (τ / 2) = 10 / τ := by
  have h1 : 5 / (τ / 2) = 5 * (2 / τ) := by
    rw [div_eq_mul_inv, inv_div]
  rw [h1]
  ring

private theorem twelve_div_sqrt_half_eq {τ : ℝ} (hτ : 0 < τ) :
    12 / Real.sqrt (τ / 4) = 24 / Real.sqrt τ := by
  have hsq : Real.sqrt (τ / 4) = Real.sqrt τ / 2 := by
    rw [Real.sqrt_div hτ.le 4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq, div_eq_mul_inv, inv_div]
  ring

private theorem oscIntegrand_continuous (τ x β γ : ℝ) :
    Continuous (oscIntegrand τ x β γ) := by
  unfold oscIntegrand
  fun_prop

private theorem amp_hasDerivAt (x γ s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-x * γ * Real.cosh t))
      (Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s)) s :=
  ((Real.hasDerivAt_cosh s).const_mul (-x * γ)).exp

private theorem phase_hasDerivAt (τ x β s : ℝ) :
    HasDerivAt (fun t : ℝ => τ * t - x * β * Real.sinh t) (τ - x * β * Real.cosh s) s := by
  have h := ((hasDerivAt_id s).const_mul τ).sub ((Real.hasDerivAt_sinh s).const_mul (x * β))
  exact h.congr_deriv (by ring)

private theorem phaseDeriv_hasDerivAt (τ x β s : ℝ) :
    HasDerivAt (fun t : ℝ => τ - x * β * Real.cosh t) (-x * β * Real.sinh s) s := by
  have h := (hasDerivAt_const s τ).sub ((Real.hasDerivAt_cosh s).const_mul (x * β))
  exact h.congr_deriv (by ring)

private theorem amp_deriv_continuous (x γ : ℝ) :
    Continuous (fun s : ℝ => Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s)) := by
  fun_prop

private theorem phaseDeriv2_continuous (x β : ℝ) :
    Continuous (fun s : ℝ => -x * β * Real.sinh s) := by fun_prop

private theorem amp_abs_le_one {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) (s : ℝ) :
    |Real.exp (-x * γ * Real.cosh s)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have h1 : 0 ≤ x * γ * Real.cosh s := by positivity
  linarith

private theorem integral_abs_amp_deriv_le_one {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, |Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s)| ≤ 1 := by
  have hneg : ∀ s ∈ Set.Icc a b,
      Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s) ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hsinh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs0
    have hxγ : 0 ≤ x * γ := mul_nonneg hx.le hγ.le
    have h2 : 0 ≤ x * γ * Real.sinh s := mul_nonneg hxγ hsinh
    have h3 : -x * γ * Real.sinh s ≤ 0 := by
      have h4 : -x * γ * Real.sinh s = -(x * γ * Real.sinh s) := by ring
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h3
  have hEq : ∫ s in a..b, |Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s)| =
      -∫ s in a..b, Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab] at hs
    exact abs_of_nonpos (hneg s hs)
  have hFTC : ∫ s in a..b, Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s) =
      Real.exp (-x * γ * Real.cosh b) - Real.exp (-x * γ * Real.cosh a) := by
    have hder : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => Real.exp (-x * γ * Real.cosh t))
        (Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s)) s :=
      fun s _ => amp_hasDerivAt x γ s
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((amp_deriv_continuous x γ).intervalIntegrable a b)
  rw [hEq, hFTC]
  have hAa : Real.exp (-x * γ * Real.cosh a) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ x * γ * Real.cosh a := by positivity
    linarith
  have hAb : 0 ≤ Real.exp (-x * γ * Real.cosh b) := (Real.exp_pos _).le
  linarith

private theorem segment_one_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) :
    ‖∫ s in (0 : ℝ)..Real.arsinh (τ / (4 * (x * β))), oscIntegrand τ x β γ s‖ ≤ 10 / τ := by
  have hτpos : 0 < τ := by linarith
  have hc : 0 < x * β := mul_pos hx hβ0
  have hcs : x * β ≤ τ / 3 := by
    have h1 : x * β ≤ x := mul_le_of_le_one_right hx.le hβ1
    linarith
  set sStar : ℝ := Real.arsinh (τ / (4 * (x * β)))
  have hsStar0 : 0 ≤ sStar := Real.arsinh_nonneg_iff.mpr (by positivity)
  have hcoshStar : Real.cosh sStar = Real.sqrt (1 + (τ / (4 * (x * β))) ^ 2) :=
    Real.cosh_arsinh _
  have hgl : ∀ s ∈ Set.Icc (0 : ℝ) sStar, τ / 2 ≤ |τ - x * β * Real.cosh s| := by
    intro s hs
    have hcosh : Real.cosh s ≤ Real.cosh sStar :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hs.1, abs_of_nonneg hsStar0]; exact hs.2)
    have hle : x * β * Real.cosh s ≤ x * β * Real.cosh sStar :=
      mul_le_mul_of_nonneg_left hcosh hc.le
    have hstar : x * β * Real.cosh sStar ≤ τ / 2 := by
      rw [hcoshStar]
      exact mul_sqrt_le_half hc hcs hτpos
    have hpos : 0 ≤ τ - x * β * Real.cosh s := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  have hsign : ∀ s ∈ Set.Icc (0 : ℝ) sStar, -x * β * Real.sinh s ≤ 0 := by
    intro s hs
    have hsinh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.1
    have hneg1 : -x * β * Real.sinh s = -(x * β * Real.sinh s) := by ring
    have h4 : 0 ≤ x * β * Real.sinh s := mul_nonneg hc.le hsinh
    linarith
  have h := vdc_first_deriv_bound
    (A := fun s : ℝ => Real.exp (-x * γ * Real.cosh s))
    (φ := fun s : ℝ => τ * s - x * β * Real.sinh s)
    (g := fun s : ℝ => τ - x * β * Real.cosh s)
    (A' := fun s : ℝ => Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s))
    (g' := fun s : ℝ => -x * β * Real.sinh s)
    (a := 0) (b := sStar) (lam := τ / 2) (MA := 1) (VA := 1)
    hsStar0 (fun s => amp_hasDerivAt x γ s) (fun s => phase_hasDerivAt τ x β s)
    (fun s => phaseDeriv_hasDerivAt τ x β s) (amp_deriv_continuous x γ)
    (phaseDeriv2_continuous x β) (by positivity) (Or.inr hsign) hgl
    (fun s _ => amp_abs_le_one hx hγ s) (integral_abs_amp_deriv_le_one hx hγ le_rfl hsStar0)
  calc ‖∫ s in (0 : ℝ)..sStar, oscIntegrand τ x β γ s‖ ≤ (4 * 1 + 1) / (τ / 2) := h
    _ = 5 / (τ / 2) := by norm_num
    _ = 10 / τ := five_div_half_eq τ

private theorem segment_two_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) :
    ‖∫ s in Real.arsinh (τ / (4 * (x * β)))..Real.arsinh (2 * τ / (x * β)),
        oscIntegrand τ x β γ s‖ ≤ 24 / Real.sqrt τ := by
  have hτpos : 0 < τ := by linarith
  have hc : 0 < x * β := mul_pos hx hβ0
  set sStar : ℝ := Real.arsinh (τ / (4 * (x * β)))
  set SCut : ℝ := Real.arsinh (2 * τ / (x * β))
  have hsStar0 : 0 ≤ sStar := Real.arsinh_nonneg_iff.mpr (by positivity)
  have hsle : sStar ≤ SCut := Real.arsinh_le_arsinh.mpr (by
    have hp : 0 ≤ τ * (x * β) := mul_nonneg hτpos.le hc.le
    have h8 : 2 * τ * (4 * (x * β)) = 8 * (τ * (x * β)) := by ring
    have hkey : τ * (x * β) ≤ 2 * τ * (4 * (x * β)) := by linarith
    exact (div_le_div_iff₀ (by positivity) hc).mpr hkey)
  have hsinhStar : Real.sinh sStar = τ / (4 * (x * β)) := Real.sinh_arsinh _
  have hmu : ∀ s ∈ Set.Icc sStar SCut, -x * β * Real.sinh s ≤ -(τ / 4) := by
    intro s hs
    have hsinh : Real.sinh sStar ≤ Real.sinh s := Real.sinh_le_sinh.mpr hs.1
    have hstar : x * β * Real.sinh sStar = τ / 4 := by
      have hnn : 4 * (x * β) ≠ 0 := by positivity
      rw [hsinhStar]
      have h7 : x * β * (τ / (4 * (x * β))) = (x * β) * τ / (4 * (x * β)) := by ring
      rw [h7, div_eq_iff hnn]
      ring
    have hmono : x * β * Real.sinh sStar ≤ x * β * Real.sinh s :=
      mul_le_mul_of_nonneg_left hsinh hc.le
    have hneg1 : -x * β * Real.sinh s = -(x * β * Real.sinh s) := by ring
    linarith
  have h := vdc_second_deriv_neg_bound
    (A := fun s : ℝ => Real.exp (-x * γ * Real.cosh s))
    (φ := fun s : ℝ => τ * s - x * β * Real.sinh s)
    (g := fun s : ℝ => τ - x * β * Real.cosh s)
    (A' := fun s : ℝ => Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s))
    (g' := fun s : ℝ => -x * β * Real.sinh s)
    (a := sStar) (b := SCut) (mu := τ / 4) (MA := 1) (VA := 1)
    hsle (fun s => amp_hasDerivAt x γ s) (fun s => phase_hasDerivAt τ x β s)
    (fun s => phaseDeriv_hasDerivAt τ x β s) (amp_deriv_continuous x γ)
    (phaseDeriv2_continuous x β) (by positivity) hmu
    (fun s _ => amp_abs_le_one hx hγ s)
    (integral_abs_amp_deriv_le_one hx hγ hsStar0 hsle)
  calc ‖∫ s in sStar..SCut, oscIntegrand τ x β γ s‖
      ≤ (10 * 1 + 2 * 1) / Real.sqrt (τ / 4) := h
    _ = 12 / Real.sqrt (τ / 4) := by norm_num
    _ = 24 / Real.sqrt τ := twelve_div_sqrt_half_eq hτpos

private theorem segment_three_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) {M : ℝ} (hM : Real.arsinh (2 * τ / (x * β)) ≤ M) :
    ‖∫ s in Real.arsinh (2 * τ / (x * β))..M, oscIntegrand τ x β γ s‖ ≤ 5 / τ := by
  have hτpos : 0 < τ := by linarith
  have hc : 0 < x * β := mul_pos hx hβ0
  set SCut : ℝ := Real.arsinh (2 * τ / (x * β))
  have hSCut0 : 0 ≤ SCut := Real.arsinh_nonneg_iff.mpr (by positivity)
  have hcoshCut : Real.cosh SCut = Real.sqrt (1 + (2 * τ / (x * β)) ^ 2) := Real.cosh_arsinh _
  have hgl : ∀ s ∈ Set.Icc SCut M, τ ≤ |τ - x * β * Real.cosh s| := by
    intro s hs
    have hs0 : 0 ≤ s := hSCut0.trans hs.1
    have hcosh : Real.cosh SCut ≤ Real.cosh s :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hSCut0, abs_of_nonneg hs0]; exact hs.1)
    have hle : x * β * Real.cosh SCut ≤ x * β * Real.cosh s :=
      mul_le_mul_of_nonneg_left hcosh hc.le
    have hcut : 2 * τ ≤ x * β * Real.cosh SCut := by
      rw [hcoshCut]
      exact two_mul_le_mul_sqrt hc hτpos
    have hneg : τ - x * β * Real.cosh s ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  have hsign : ∀ s ∈ Set.Icc SCut M, -x * β * Real.sinh s ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := hSCut0.trans hs.1
    have hsinh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs0
    have hneg1 : -x * β * Real.sinh s = -(x * β * Real.sinh s) := by ring
    have h4 : 0 ≤ x * β * Real.sinh s := mul_nonneg hc.le hsinh
    linarith
  have h := vdc_first_deriv_bound
    (A := fun s : ℝ => Real.exp (-x * γ * Real.cosh s))
    (φ := fun s : ℝ => τ * s - x * β * Real.sinh s)
    (g := fun s : ℝ => τ - x * β * Real.cosh s)
    (A' := fun s : ℝ => Real.exp (-x * γ * Real.cosh s) * (-x * γ * Real.sinh s))
    (g' := fun s : ℝ => -x * β * Real.sinh s)
    (a := SCut) (b := M) (lam := τ) (MA := 1) (VA := 1)
    hM (fun s => amp_hasDerivAt x γ s) (fun s => phase_hasDerivAt τ x β s)
    (fun s => phaseDeriv_hasDerivAt τ x β s) (amp_deriv_continuous x γ)
    (phaseDeriv2_continuous x β) hτpos (Or.inr hsign) hgl
    (fun s _ => amp_abs_le_one hx hγ s)
    (integral_abs_amp_deriv_le_one hx hγ hSCut0 hM)
  calc ‖∫ s in SCut..M, oscIntegrand τ x β γ s‖ ≤ (4 * 1 + 1) / τ := h
    _ = 5 / τ := by norm_num

private theorem half_line_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) {M : ℝ} (hM : Real.arsinh (2 * τ / (x * β)) ≤ M) :
    ‖∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s‖ ≤ 24 / Real.sqrt τ + 15 / τ := by
  have hFc : Continuous (oscIntegrand τ x β γ) := oscIntegrand_continuous τ x β γ
  have hFi : ∀ a b : ℝ, IntervalIntegrable (oscIntegrand τ x β γ) volume a b :=
    fun a b => hFc.intervalIntegrable a b
  set sStar : ℝ := Real.arsinh (τ / (4 * (x * β)))
  set SCut : ℝ := Real.arsinh (2 * τ / (x * β))
  have hb1 := segment_one_bound hx hβ0 hβ1 hγ h3
  have hb2 := segment_two_bound hx hβ0 hγ h3
  have hb3 := segment_three_bound hx hβ0 hγ h3 hM
  have hsplit : ∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s =
      (∫ s in (0 : ℝ)..sStar, oscIntegrand τ x β γ s) +
        (∫ s in sStar..SCut, oscIntegrand τ x β γ s) +
        (∫ s in SCut..M, oscIntegrand τ x β γ s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi 0 sStar) (hFi sStar SCut),
      intervalIntegral.integral_add_adjacent_intervals (hFi 0 SCut) (hFi SCut M)]
  calc ‖∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s‖
      ≤ ‖∫ s in (0 : ℝ)..sStar, oscIntegrand τ x β γ s‖ +
          ‖∫ s in sStar..SCut, oscIntegrand τ x β γ s‖ +
          ‖∫ s in SCut..M, oscIntegrand τ x β γ s‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 10 / τ + 24 / Real.sqrt τ + 5 / τ := add_le_add (add_le_add hb1 hb2) hb3
    _ = 24 / Real.sqrt τ + 15 / τ := by ring

private theorem symmetric_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) {M : ℝ} (hM : Real.arsinh (2 * τ / (x * β)) ≤ M) :
    ‖∫ s in (-M)..M, oscIntegrand τ x β γ s‖ ≤ 2 * (24 / Real.sqrt τ + 15 / τ) := by
  have hτpos : 0 < τ := by linarith
  have hc : 0 < x * β := mul_pos hx hβ0
  have hSCut0 : 0 ≤ Real.arsinh (2 * τ / (x * β)) :=
    Real.arsinh_nonneg_iff.mpr (by positivity)
  have hM0 : 0 ≤ M := hSCut0.trans hM
  have hFc : Continuous (oscIntegrand τ x β γ) := oscIntegrand_continuous τ x β γ
  have hFi : ∀ a b : ℝ, IntervalIntegrable (oscIntegrand τ x β γ) volume a b :=
    fun a b => hFc.intervalIntegrable a b
  have hsplit : ∫ s in (-M)..M, oscIntegrand τ x β γ s =
      (∫ s in (-M)..0, oscIntegrand τ x β γ s) + (∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s) :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi (-M) 0) (hFi 0 M)).symm
  have hneg : ∫ s in (-M)..0, oscIntegrand τ x β γ s =
      starRingEnd ℂ (∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s) := by
    have h1 : ∫ s in (-M)..0, oscIntegrand τ x β γ s =
        ∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ (-s) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    have h2 : ∀ s : ℝ, oscIntegrand τ x β γ (-s) =
        starRingEnd ℂ (oscIntegrand τ x β γ s) := by
      intro s
      unfold oscIntegrand
      have hAe : Real.exp (-x * γ * Real.cosh (-s)) = Real.exp (-x * γ * Real.cosh s) := by
        rw [Real.cosh_neg]
      have hφe : τ * (-s) - x * β * Real.sinh (-s) = -(τ * s - x * β * Real.sinh s) := by
        rw [Real.sinh_neg]
        ring
      rw [hAe, hφe]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      ring_nf
    rw [h1, intervalIntegral.integral_congr (fun s _ => h2 s),
      intervalIntegral.integral_of_le hM0, intervalIntegral.integral_of_le hM0, ← integral_conj]
  have hhalf := half_line_bound hx hβ0 hβ1 hγ h3 hM
  calc ‖∫ s in (-M)..M, oscIntegrand τ x β γ s‖
      ≤ ‖∫ s in (-M)..0, oscIntegrand τ x β γ s‖ +
          ‖∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ = ‖∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s‖ +
          ‖∫ s in (0 : ℝ)..M, oscIntegrand τ x β γ s‖ := by
        rw [hneg, Complex.norm_conj]
    _ ≤ 2 * (24 / Real.sqrt τ + 15 / τ) := by linarith [hhalf]

private theorem whole_line_bound {τ x β γ : ℝ} (hx : 0 < x) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (h3 : 3 * x ≤ τ) :
    ‖∫ s : ℝ, oscIntegrand τ x β γ s‖ ≤ 48 / Real.sqrt τ + 30 / τ := by
  have hFc : Continuous (oscIntegrand τ x β γ) := oscIntegrand_continuous τ x β γ
  have hB : Integrable (fun t : ℝ => Real.exp (-x * γ * Real.cosh t)) volume := by
    have h := integrable_exp_neg_cosh (y := x * γ) (mul_pos hx hγ)
    have hfun : (fun t : ℝ => Real.exp (-(x * γ) * Real.cosh t)) =
        (fun t : ℝ => Real.exp (-x * γ * Real.cosh t)) := by
      funext t
      congr 1
      ring
    rwa [hfun] at h
  have hlim : Tendsto (fun n : ℕ => ∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
      oscIntegrand τ x β γ s) atTop (𝓝 (∫ s : ℝ, oscIntegrand τ x β γ s)) :=
    tendsto_integral_Ioc hFc hB (fun _ => (Real.exp_pos _).le) (fun t => by
      unfold oscIntegrand
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp_ofReal_mul_I, mul_one])
  have hlim' : Tendsto (fun n : ℕ => ‖∫ s : ℝ in (-(n : ℝ))..(n : ℝ),
      oscIntegrand τ x β γ s‖) atTop (𝓝 ‖∫ s : ℝ, oscIntegrand τ x β γ s‖) := hlim.norm
  refine le_of_tendsto hlim' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.arsinh (2 * τ / (x * β))))] with n hn
  have hM : Real.arsinh (2 * τ / (x * β)) ≤ (n : ℝ) :=
    (Nat.le_ceil (Real.arsinh (2 * τ / (x * β)))).trans (by exact_mod_cast hn)
  have h1 := symmetric_bound hx hβ0 hβ1 hγ h3 hM
  calc ‖∫ s : ℝ in (-(n : ℝ))..(n : ℝ), oscIntegrand τ x β γ s‖
      ≤ 2 * (24 / Real.sqrt τ + 15 / τ) := h1
    _ = 48 / Real.sqrt τ + 30 / τ := by ring

private theorem abs_value_le_exp_neg_mul_bound {τ x a : ℝ} (hx : 0 < x) (h3 : 3 * x ≤ τ)
    (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    |imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * (24 / Real.sqrt τ + 15 / τ) := by
  have hτ : 0 ≤ τ := by linarith
  have hshift := integral_sharpIntegrand_shift hx hτ ha0 ha1
  have hre := re_integral_sharpIntegrand (τ := τ) hx
  have hβ0 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hβ1 : Real.sin a ≤ 1 := Real.sin_le_one a
  have hγ : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩
  have hvdc := whole_line_bound (τ := τ) (x := x) (β := Real.sin a) (γ := Real.cos a)
    hx hβ0 hβ1 hγ h3
  have hnorm : ‖∫ s : ℝ, sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I)‖ ≤
      Real.exp (-τ * a) * (48 / Real.sqrt τ + 30 / τ) := by
    have h1 : ∫ s : ℝ, sharpIntegrand τ x ((s : ℂ) + (a : ℂ) * Complex.I) =
        (Real.exp (-τ * a) : ℂ) * ∫ s : ℝ, oscIntegrand τ x (Real.sin a) (Real.cos a) s := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      exact sharpIntegrand_add_I_eq τ x s a
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hvdc (Real.exp_pos _).le
  have h1 : |(∫ t : ℝ, sharpIntegrand τ x (t : ℂ)).re| ≤
      ‖∫ t : ℝ, sharpIntegrand τ x (t : ℂ)‖ := Complex.abs_re_le_norm _
  rw [hre, hshift] at h1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have h2 : 2 * |imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * (48 / Real.sqrt τ + 30 / τ) :=
    h1.trans hnorm
  have h4 : Real.exp (-τ * a) * (48 / Real.sqrt τ + 30 / τ) =
      2 * (Real.exp (-τ * a) * (24 / Real.sqrt τ + 15 / τ)) := by ring
  linarith

private theorem tendsto_sub_inv_seq {a : ℝ} :
    Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
        tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp h2
    exact h3.congr fun n => (one_div _).symm
  have h4 : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub h1
  rwa [sub_zero] at h4

private theorem tendsto_exp_neg_seq {τ C a : ℝ} :
    Tendsto (fun n : ℕ => Real.exp (-τ * (a - 1 / ((n : ℝ) + 1))) * C) atTop
      (𝓝 (Real.exp (-τ * a) * C)) := by
  have hlim := tendsto_sub_inv_seq (a := a)
  have h1 : Tendsto (fun n : ℕ => -τ * (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 (-τ * a)) :=
    hlim.const_mul (-τ)
  have h2 : Tendsto (fun n : ℕ => Real.exp (-τ * (a - 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (Real.exp (-τ * a))) :=
    (Real.continuous_exp.tendsto (-τ * a)).comp h1
  exact h2.mul_const C

/-- Sharp exponential decay of the imaginary-order modified Bessel function in
its order parameter, for a nonnegative order parameter.  For `0 < x` and
`3 * x ≤ τ`,

  `|K_{iτ}(x)| ≤ Real.exp (-τ * Real.pi / 2) * (24 / Real.sqrt τ + 15 / τ)`.

This is the internal `τ ≥ 0` form; the public statement for every real order
parameter is `abs_imaginaryOrderValue_le_exp_neg_abs_pi_half`. -/
private theorem abs_imaginaryOrderValue_le_exp_neg_pi_half
    {τ x : ℝ} (hx : 0 < x) (hτ : 3 * x ≤ τ) :
    |imaginaryOrderValue τ x| ≤
      Real.exp (-τ * Real.pi / 2) * (24 / Real.sqrt τ + 15 / τ) := by
  have hbound : ∀ a : ℝ, 0 < a → a < Real.pi / 2 →
      |imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * (24 / Real.sqrt τ + 15 / τ) :=
    fun a ha0 ha1 => abs_value_le_exp_neg_mul_bound hx hτ ha0 ha1
  have hexp : -τ * Real.pi / 2 = -τ * (Real.pi / 2) := by ring
  rw [hexp]
  have hlim2 := tendsto_exp_neg_seq (τ := τ) (C := 24 / Real.sqrt τ + 15 / τ)
    (a := Real.pi / 2)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim2 ?_
  refine Filter.Eventually.of_forall fun n => ?_
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha0 : 0 < Real.pi / 2 - 1 / ((n : ℝ) + 1) := by linarith [Real.pi_gt_three]
  have ha1 : Real.pi / 2 - 1 / ((n : ℝ) + 1) < Real.pi / 2 := by
    have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact hbound _ ha0 ha1

/-- Sharp exponential decay of the imaginary-order modified Bessel function in
its order parameter, for every real order parameter.  For `0 < x` and
`3 * x ≤ |τ|`,

  `|K_{iτ}(x)| ≤ Real.exp (-|τ| * Real.pi / 2) * (24 / Real.sqrt |τ| + 15 / |τ|)`.

The `τ ≥ 0` case is the internal lemma
`abs_imaginaryOrderValue_le_exp_neg_pi_half`; the passage to `|τ|` uses the
evenness of `imaginaryOrderValue` in `τ`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_abs_pi_half
    {τ x : ℝ} (hx : 0 < x) (hτ : 3 * x ≤ |τ|) :
    |imaginaryOrderValue τ x| ≤
      Real.exp (-|τ| * Real.pi / 2) * (24 / Real.sqrt |τ| + 15 / |τ|) := by
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · rw [abs_of_nonneg hτ0] at hτ ⊢
    exact abs_imaginaryOrderValue_le_exp_neg_pi_half hx hτ
  · rw [abs_of_neg hτ0] at hτ ⊢
    rw [← imaginaryOrderValue_neg_order τ x]
    exact abs_imaginaryOrderValue_le_exp_neg_pi_half hx hτ

/-- The same sharp estimate in the form used by the `K` kernel of the continuous
spectrum: with `τ = 2 * r` and `3 * x ≤ 2 * |r|`,

  `|K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) *
    (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))`. -/
theorem abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half
    {r x : ℝ} (hx : 0 < x) (hr : 3 * x ≤ 2 * |r|) :
    |imaginaryOrderValue (2 * r) x| ≤
      Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h : 3 * x ≤ |2 * r| := by
    rw [abs_mul, abs_of_pos h2]
    exact hr
  have hmain := abs_imaginaryOrderValue_le_exp_neg_abs_pi_half hx h
  have hexp : -|2 * r| * Real.pi / 2 = -|r| * Real.pi := by
    rw [abs_mul, abs_of_pos h2]
    ring
  have hsqrt : Real.sqrt |2 * r| = Real.sqrt (2 * |r|) := by
    rw [abs_mul, abs_of_pos h2]
  have hdiv : 15 / |2 * r| = 15 / (2 * |r|) := by
    rw [abs_mul, abs_of_pos h2]
  rw [hexp, hsqrt, hdiv] at hmain
  exact hmain

end BesselKSharp
end GoldbachCircleToolkit
