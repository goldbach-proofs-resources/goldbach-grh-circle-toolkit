import GoldbachCircleToolkit.BesselKImaginaryOrderDecayKit
import GoldbachCircleToolkit.BesselKImaginaryOrderSharpDecayKit
import GoldbachCircleToolkit.KuznetsovBesselTransformsKit

/-!
# Spectral decay of the positive-axis Maass `K` transform

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.  Equation (1.23), numbered in the upstream docstrings,
integrates the continuous-spectrum kernel `K_{2ir}` over the whole positive axis.  The printed
page was not read.  Upstream `KuznetsovBesselTransformsKit` defines both the windowed form

```text
maassKTransform r φ a b = (4 / Real.pi * Real.cosh (Real.pi * r)) •
  ∫ x in Icc a b, besselKKernel r φ x
```

and the positive-axis form `maassKPositiveAxisTransform r φ`, and proves only their
algebraic symmetries together with the integrability of the kernel.  The module
`KuznetsovKDecayKit` proves the spectral estimate for the windowed form under the
restriction `3 * b ≤ 2 * |r|`, which puts the whole window inside the range where the
sharp order-parameter decay of the kernel applies, and it records that the positive-axis
transform is not covered.

This file removes that restriction and covers the positive axis.

## The two regimes of the kernel

For `1 ≤ |r|` and `0 < x` the kernel splits at `x = 2 * |r| / 3`.

* On `3 * x ≤ 2 * |r|` the sharp order-parameter decay
  `BesselKSharp.abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half` gives

  ```text
  |K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)).
  ```

* On `2 * |r| / 3 ≤ x` the horizontal contour shift
  `BesselK.abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero` is used with the shift
  `a = Real.pi / 2 - 1 / |r|`, which satisfies `0 < a < Real.pi / 2` because `1 / |r| ≤ 1`.
  The shifted order factor is `Real.exp (-2 * |r| * a) = Real.exp (-|r| * Real.pi + 2)`,
  and the remaining factor is the order-zero value at
  `x * Real.cos a = x * Real.sin (1 / |r|)`.  Since
  `1 / (2 * |r|) ≤ Real.sin (1 / |r|)` for `1 ≤ |r|`, that argument is at least `1 / 3` on
  this regime.  The order-zero value is antitone in its argument, and
  `BesselK.value_le_scaled_gaussian_tail` at `1 / 3` evaluates to
  `Real.exp (-(1 / 3)) * Real.sqrt (3 * Real.pi)`.  Hence

  ```text
  |K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)).
  ```

Both regimes therefore share the common prefactor `Real.exp (-|r| * Real.pi)`, which is
exactly what the normalization `Real.cosh (Real.pi * r)` of (1.23) absorbs through
`Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi) = (1 + Real.exp (-2 * |r| * Real.pi)) / 2`.

## What is proved

* `abs_imaginaryOrderValue_two_mul_le_of_two_thirds` -- the large-argument regime above.
* `norm_maassKTransform_le_of_one_le_abs` -- for `1 ≤ |r|`, `0 < a` and continuous `φ`, the
  windowed transform of (1.23) satisfies the estimate below without any restriction
  relating `b` and `r`.
* `norm_maassKPositiveAxisTransform_le` -- the same estimate for the positive-axis
  transform of (1.23) when `φ` is continuous and supported in a compact interval
  `[a,b]` with `0 < a`.

```text
‖maassKPositiveAxisTransform r φ‖ ≤
  (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
    (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
      Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) * ∫ x in Icc a b, ‖φ x‖ / x
```

## What is not proved

No Kuznetsov trace formula is proved, neither Kuznetsov identity is proved, the `J`
transform is untouched, and nothing in this file touches any estimate of
Deshouillers--Iwaniec, including (1.25), (1.26), (1.27) and Proposition 3, or any step of
the hybrid large sieve.  The hypothesis `1 ≤ |r|` is not removed: the two regimes above
meet at `x = 2 * |r| / 3`, and the shift `1 / |r|` used for the large-argument regime is
only admissible in that range.  The constants `24`, `15` and
`Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)` are not claimed to be optimal.
-/

public section

open MeasureTheory Set

namespace GoldbachCircleToolkit
namespace KuznetsovKPositiveAxisDecay

open BesselK BesselKSharp KuznetsovBesselTransforms

/-! ## 1. Elementary bounds for the contour shift -/

/-- For `1 ≤ |r|` the shift `1 / |r|` is at most `1`. -/
private theorem one_div_abs_le_one {r : ℝ} (hr : 1 ≤ |r|) : 1 / |r| ≤ 1 := by
  have hpos : 0 < |r| := lt_of_lt_of_le zero_lt_one hr
  rw [div_le_iff₀ hpos]
  linarith

/-- For `1 ≤ |r|` the shift `1 / |r|` is positive. -/
private theorem one_div_abs_pos {r : ℝ} (hr : 1 ≤ |r|) : 0 < 1 / |r| := by
  have hpos : 0 < |r| := lt_of_lt_of_le zero_lt_one hr
  exact div_pos one_pos hpos

/-- The elementary lower bound `1 / (2 * |r|) ≤ Real.sin (1 / |r|)` for `1 ≤ |r|`. -/
private theorem half_inv_le_sin {r : ℝ} (hr : 1 ≤ |r|) :
    1 / (2 * |r|) ≤ Real.sin (1 / |r|) := by
  have hu0 : 0 ≤ 1 / |r| := (one_div_abs_pos hr).le
  have hu1 : 1 / |r| ≤ Real.pi / 2 :=
    (one_div_abs_le_one hr).trans (by linarith [Real.pi_gt_three])
  have hsin : 2 / Real.pi * (1 / |r|) ≤ Real.sin (1 / |r|) := Real.mul_le_sin hu0 hu1
  have hhalf : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  calc
    1 / (2 * |r|) = (1 / 2 : ℝ) * (1 / |r|) := by ring
    _ ≤ 2 / Real.pi * (1 / |r|) := mul_le_mul_of_nonneg_right hhalf hu0
    _ ≤ Real.sin (1 / |r|) := hsin

/-! ## 2. The kernel away from the sharp range -/

/-- For `1 ≤ |r|` and `2 * |r| / 3 ≤ x`, the continuous-spectrum kernel of (1.23)
satisfies

```text
|K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)).
```

The proof shifts the horizontal contour by `a = Real.pi / 2 - 1 / |r|` and then bounds
the order-zero value at `x * Real.sin (1 / |r|)`, whose argument is at least `1 / 3` in
this regime. -/
theorem abs_imaginaryOrderValue_two_mul_le_of_two_thirds {r x : ℝ} (hr : 1 ≤ |r|)
    (hx : 0 < x) (hxr : 2 * |r| / 3 ≤ x) :
    |BesselK.imaginaryOrderValue (2 * r) x| ≤
      Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) := by
  have hpos : 0 < |r| := lt_of_lt_of_le zero_lt_one hr
  let a : ℝ := Real.pi / 2 - 1 / |r|
  have ha0 : 0 < a := by
    have h1 : 1 / |r| ≤ 1 := one_div_abs_le_one hr
    have h2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    dsimp [a]
    linarith
  have ha1 : a < Real.pi / 2 := by
    have h1 : 0 < 1 / |r| := one_div_abs_pos hr
    dsimp [a]
    linarith
  have hshift := BesselK.abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero
    (τ := 2 * r) (x := x) (a := a) hx ha0 ha1
  have habs : |2 * r| = 2 * |r| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs] at hshift
  have hexp : -(2 * |r|) * a = -|r| * Real.pi + 2 := by
    have hmul : (2 * |r|) * (1 / |r|) = 2 := by
      calc (2 * |r|) * (1 / |r|) = 2 * (|r| * |r|⁻¹) := by ring
        _ = 2 * 1 := by rw [mul_inv_cancel₀ hpos.ne']
        _ = 2 := mul_one 2
    calc -(2 * |r|) * a = -(2 * |r|) * (Real.pi / 2 - 1 / |r|) := rfl
      _ = -(2 * |r|) * (Real.pi / 2) + (2 * |r|) * (1 / |r|) := by ring
      _ = -|r| * Real.pi + 2 := by rw [hmul]; ring
  have hcos : Real.cos a = Real.sin (1 / |r|) := Real.cos_pi_div_two_sub (1 / |r|)
  have hsin : 1 / (2 * |r|) ≤ Real.sin (1 / |r|) := half_inv_le_sin hr
  have hy : 1 / 3 ≤ x * Real.sin (1 / |r|) := by
    have hmul : (2 * |r| / 3) * (1 / (2 * |r|)) ≤ x * Real.sin (1 / |r|) :=
      mul_le_mul hxr hsin (by positivity) (by positivity)
    have hval : (2 * |r| / 3) * (1 / (2 * |r|)) = 1 / 3 := by
      field_simp [hpos.ne']
    linarith
  have hanti : BesselK.value 0 (x * Real.sin (1 / |r|)) ≤ BesselK.value 0 (1 / 3) :=
    BesselK.value_antitone_in_x_of_pos (ν := 0) (x := 1 / 3)
      (y := x * Real.sin (1 / |r|)) (by norm_num) hy
  have hzero : BesselK.value 0 (1 / 3) ≤
      Real.exp (-(1 / 3 : ℝ)) * Real.sqrt (3 * Real.pi) := by
    have hg := BesselK.value_le_scaled_gaussian_tail (ν := 0) (x := 1 / 3) (by norm_num)
    have hexp0 : -(1 / 3 : ℝ) + (0 : ℝ) ^ 2 / (1 / 3) = -(1 / 3 : ℝ) := by norm_num
    have hsq : Real.sqrt (Real.pi / ((1 / 3 : ℝ) / 4)) = 2 * Real.sqrt (3 * Real.pi) := by
      have h1 : Real.pi / ((1 / 3 : ℝ) / 4) = (2 : ℝ) ^ 2 * (3 * Real.pi) := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hhalf : Real.exp (-(1 / 3 : ℝ)) * (2 * Real.sqrt (3 * Real.pi)) / 2 =
        Real.exp (-(1 / 3 : ℝ)) * Real.sqrt (3 * Real.pi) := by ring
    rw [hexp0, hsq] at hg
    linarith
  calc
    |BesselK.imaginaryOrderValue (2 * r) x|
      ≤ Real.exp (-(2 * |r|) * a) * BesselK.value 0 (x * Real.cos a) := hshift
    _ = Real.exp (-|r| * Real.pi + 2) * BesselK.value 0 (x * Real.sin (1 / |r|)) := by
        rw [hexp, hcos]
    _ ≤ Real.exp (-|r| * Real.pi + 2) *
        (Real.exp (-(1 / 3 : ℝ)) * Real.sqrt (3 * Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact hanti.trans hzero
    _ = Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) := by
        rw [Real.exp_add]
        have h2 : Real.exp 2 * Real.exp (-(1 / 3 : ℝ)) = Real.exp (5 / 3) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (Real.exp (-|r| * Real.pi) * Real.exp 2) *
              (Real.exp (-(1 / 3 : ℝ)) * Real.sqrt (3 * Real.pi))
            = Real.exp (-|r| * Real.pi) *
              (Real.exp 2 * Real.exp (-(1 / 3 : ℝ))) * Real.sqrt (3 * Real.pi) := by ring
          _ = Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) := by
              rw [h2]
              ring

/-! ## 3. A pointwise bound for the `K` kernel on the whole positive axis -/

/-- For `1 ≤ |r|` and `0 < x`, the kernel of (1.23) is bounded by the sum of the two
regime constants, with the common factor `Real.exp (-|r| * Real.pi)`. -/
private theorem norm_besselKKernel_le {r x : ℝ} (hr : 1 ≤ |r|) (hx : 0 < x) (φ : ℝ → ℂ) :
    ‖besselKKernel r φ x‖ ≤
      Real.exp (-|r| * Real.pi) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) *
        (‖φ x‖ / x) := by
  have hK : ‖besselKKernel r φ x‖ =
      |BesselK.imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x := by
    unfold besselKKernel
    rw [norm_mul, norm_mul]
    have h1 : ‖(BesselK.imaginaryOrderValue (2 * r) x : ℂ)‖ =
        |BesselK.imaginaryOrderValue (2 * r) x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖((x⁻¹ : ℝ) : ℂ)‖ = x⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hx]
    rw [h1, h2]
    ring
  have hP : 0 ≤ 24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) := by positivity
  have hE : 0 ≤ Real.exp (5 / 3) * Real.sqrt (3 * Real.pi) := by positivity
  have hstep : |BesselK.imaginaryOrderValue (2 * r) x| ≤
      Real.exp (-|r| * Real.pi) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) := by
    rcases le_or_gt (3 * x) (2 * |r|) with hsharp | hlarge
    · have h1 := BesselKSharp.abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half
        (r := r) hx hsharp
      have h2 : Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)) ≤
          Real.exp (-|r| * Real.pi) *
            (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
              Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      exact h1.trans h2
    · have hxr : 2 * |r| / 3 ≤ x := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
        linarith
      have h1 := abs_imaginaryOrderValue_two_mul_le_of_two_thirds hr hx hxr
      have h2 : Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) ≤
          Real.exp (-|r| * Real.pi) *
            (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
              Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      exact h1.trans h2
  rw [hK]
  calc
    |BesselK.imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x
      ≤ (Real.exp (-|r| * Real.pi) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) * ‖φ x‖ / x := by
        apply div_le_div_of_nonneg_right _ hx.le
        exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
    _ = Real.exp (-|r| * Real.pi) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) *
          (‖φ x‖ / x) := by ring

/-! ## 4. Integrability and the reduction to a compact window -/

/-- The function `‖φ x‖ / x` is integrable on the whole real line for a continuous test
function supported in a compact interval bounded away from zero. -/
private theorem integrable_norm_div_of_compact_support {φ : ℝ → ℂ} (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hsupp : Function.support φ ⊆ Icc a b) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ / x) := by
  rw [← integrableOn_univ, ← compl_union_self (Icc a b), integrableOn_union]
  refine ⟨?_, ?_⟩
  · apply integrableOn_zero.congr_fun
    · intro x hx
      have hxφ : φ x = 0 := by
        by_contra hne
        exact hx (hsupp (Function.mem_support.mpr hne))
      simp [hxφ]
    · exact measurableSet_Icc.compl
  · have hcont : ContinuousOn (fun x : ℝ ↦ ‖φ x‖ / x) (Icc a b) :=
      hφ.norm.continuousOn.div continuousOn_id (fun x hx ↦ (ha.trans_le hx.1).ne')
    exact hcont.integrableOn_compact isCompact_Icc

/-- A set integral over the positive axis agrees with the set integral over a compact
window whenever the integrand vanishes outside that window and the window starts above
zero. -/
private theorem setIntegral_Ioi_eq_setIntegral_Icc {a b : ℝ} (ha : 0 < a)
    {g : ℝ → ℝ} (hvan : ∀ x : ℝ, x ∉ Icc a b → g x = 0) :
    ∫ x in Ioi (0 : ℝ), g x = ∫ x in Icc a b, g x := by
  have hcongr : EqOn ((Icc a b).indicator g) g (Ioi 0) := by
    intro x _
    by_cases hx : x ∈ Icc a b
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx]
      exact (hvan x hx).symm
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [setIntegral_indicator measurableSet_Icc]
  have hinter : Ioi (0 : ℝ) ∩ Icc a b = Icc a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · intro hx
      exact ⟨lt_of_lt_of_le ha hx.1, hx⟩
  rw [hinter]

/-- The normalization of (1.23) absorbs the exponential factor of the kernel:
`Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi) = (1 + Real.exp (-2 * |r| * Real.pi)) / 2`. -/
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

/-- The normalization of (1.23) times the exponential factor of the kernel. -/
private theorem prefactor_mul_exp (r : ℝ) :
    (4 / Real.pi * Real.cosh (Real.pi * r)) * Real.exp (-|r| * Real.pi) =
      2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) := by
  have h := cosh_mul_exp_neg_abs r
  calc
    (4 / Real.pi * Real.cosh (Real.pi * r)) * Real.exp (-|r| * Real.pi)
      = 4 / Real.pi * (Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi)) := by ring
    _ = 4 / Real.pi * ((1 + Real.exp (-2 * |r| * Real.pi)) / 2) := by rw [h]
    _ = 2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) := by ring

/-! ## 5. The two transform estimates -/

/-- For `1 ≤ |r|`, `0 < a` and a continuous test function, the windowed Maass `K`
transform of (1.23) satisfies the spectral estimate below, with no restriction relating
the window and the spectral parameter. -/
theorem norm_maassKTransform_le_of_one_le_abs {r a b : ℝ} (hr : 1 ≤ |r|) (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassKTransform r φ a b‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
        ∫ x in Icc a b, ‖φ x‖ / x := by
  let B : ℝ := Real.exp (-|r| * Real.pi) *
    (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
      Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))
  let C : ℝ := 4 / Real.pi * Real.cosh (Real.pi * r)
  have hC0 : 0 ≤ C :=
    mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
      (Real.cosh_pos (Real.pi * r)).le
  have hintK : IntegrableOn (besselKKernel r φ) (Icc a b) :=
    besselKKernel_integrableOn r φ hφ ha
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖φ x‖ / x) (Icc a b) :=
    hφ.norm.continuousOn.div continuousOn_id (fun x hx ↦ (ha.trans_le hx.1).ne')
  have hintD : IntegrableOn (fun x : ℝ ↦ B * (‖φ x‖ / x)) (Icc a b) :=
    (hcont.integrableOn_compact isCompact_Icc).const_mul B
  have hbound : ∀ᵐ x ∂(volume.restrict (Icc a b)),
      ‖besselKKernel r φ x‖ ≤ B * (‖φ x‖ / x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact norm_besselKKernel_le hr (ha.trans_le hx.1) φ
  have hmono : ∫ x in Icc a b, ‖besselKKernel r φ x‖ ≤
      ∫ x in Icc a b, B * (‖φ x‖ / x) :=
    integral_mono_ae hintK.norm hintD hbound
  have hconst : ∫ x in Icc a b, B * (‖φ x‖ / x) = B * ∫ x in Icc a b, ‖φ x‖ / x :=
    integral_const_mul B _
  calc
    ‖maassKTransform r φ a b‖
      = C * ‖∫ x in Icc a b, besselKKernel r φ x‖ := by
          unfold maassKTransform
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
    _ ≤ C * ∫ x in Icc a b, ‖besselKKernel r φ x‖ :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm (besselKKernel r φ)) hC0
    _ ≤ C * (B * ∫ x in Icc a b, ‖φ x‖ / x) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [← hconst]
          exact hmono
    _ = (C * Real.exp (-|r| * Real.pi)) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) *
          ∫ x in Icc a b, ‖φ x‖ / x := by
          dsimp [B, C]
          ring
    _ = (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
          ∫ x in Icc a b, ‖φ x‖ / x := by
          rw [prefactor_mul_exp]

/-- For `1 ≤ |r|`, `0 < a` and a continuous test function supported in the compact
window `[a,b]`, the positive-axis Maass `K` transform of (1.23) satisfies the same
spectral estimate as the windowed form. -/
theorem norm_maassKPositiveAxisTransform_le {r a b : ℝ} (hr : 1 ≤ |r|) (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hsupp : Function.support φ ⊆ Icc a b) :
    ‖maassKPositiveAxisTransform r φ‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
        ∫ x in Icc a b, ‖φ x‖ / x := by
  let B : ℝ := Real.exp (-|r| * Real.pi) *
    (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
      Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))
  let C : ℝ := 4 / Real.pi * Real.cosh (Real.pi * r)
  have hC0 : 0 ≤ C :=
    mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
      (Real.cosh_pos (Real.pi * r)).le
  have hintK : Integrable (besselKKernel r φ) :=
    besselKKernel_integrable_of_compact_support r φ hφ ha hsupp
  have hintKon : IntegrableOn (besselKKernel r φ) (Ioi 0) := hintK.integrableOn
  have hintD : IntegrableOn (fun x : ℝ ↦ B * (‖φ x‖ / x)) (Ioi 0) :=
    (integrable_norm_div_of_compact_support hφ ha hsupp).integrableOn.const_mul B
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖besselKKernel r φ x‖ ≤ B * (‖φ x‖ / x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_besselKKernel_le hr hx φ
  have hmono : ∫ x in Ioi (0 : ℝ), ‖besselKKernel r φ x‖ ≤
      ∫ x in Ioi (0 : ℝ), B * (‖φ x‖ / x) :=
    integral_mono_ae hintKon.norm hintD hbound
  have hconst : ∫ x in Ioi (0 : ℝ), B * (‖φ x‖ / x) =
      B * ∫ x in Ioi (0 : ℝ), ‖φ x‖ / x := integral_const_mul B _
  have hvan : ∀ x : ℝ, x ∉ Icc a b → ‖φ x‖ / x = 0 := by
    intro x hx
    have hxφ : φ x = 0 := by
      by_contra hne
      exact hx (hsupp (Function.mem_support.mpr hne))
    simp [hxφ]
  have hwin : ∫ x in Ioi (0 : ℝ), ‖φ x‖ / x = ∫ x in Icc a b, ‖φ x‖ / x :=
    setIntegral_Ioi_eq_setIntegral_Icc ha hvan
  calc
    ‖maassKPositiveAxisTransform r φ‖
      = C * ‖∫ x in Ioi (0 : ℝ), besselKKernel r φ x‖ := by
          unfold maassKPositiveAxisTransform
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
    _ ≤ C * ∫ x in Ioi (0 : ℝ), ‖besselKKernel r φ x‖ :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm (besselKKernel r φ)) hC0
    _ ≤ C * (B * ∫ x in Ioi (0 : ℝ), ‖φ x‖ / x) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [← hconst]
          exact hmono
    _ = (C * Real.exp (-|r| * Real.pi)) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)) *
          ∫ x in Ioi (0 : ℝ), ‖φ x‖ / x := by
          dsimp [B, C]
          ring
    _ = (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
          ∫ x in Ioi (0 : ℝ), ‖φ x‖ / x := by
          rw [prefactor_mul_exp]
    _ = (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
          (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
            Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
          ∫ x in Icc a b, ‖φ x‖ / x := by
          rw [hwin]

end KuznetsovKPositiveAxisDecay
end GoldbachCircleToolkit
