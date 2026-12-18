import GoldbachCircleToolkit.KuznetsovJTransformRZeroKit

/-!
# The positive-axis Maass `J` transform at spectral parameter zero

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.  Equation (1.22) of that paper integrates the
normalized Maass `J` kernel over the whole positive axis.  The upstream module
`KuznetsovBesselTransformsKit` defines that positive-axis transform away from spectral
parameter zero, and the module `KuznetsovJTransformRZeroKit` proves the removable value at
zero of the windowed form of the same transform.  This file carries that removable value
over to the positive-axis form.

## The reduction

Suppose `φ` is continuous and supported in a compact interval `[a,b]` with `0 < a`.  On
the positive axis the integrand of (1.22) vanishes outside `[a,b]`, because it is a
multiple of `φ x`.  The two set-integral identities `setIntegral_congr_fun` and
`setIntegral_indicator` of Mathlib therefore turn the positive-axis integral into the
window integral, and `Ioi 0 ∩ Icc a b = Icc a b` finishes the reduction.  Neither identity
needs an integrability hypothesis.  The window statement then applies.

An equivalent special case of this reduction for the transform itself already exists
upstream in `KuznetsovJGreen` as `maassJPositiveAxisTransform_eq_window`.  This file keeps
its own general form: the same reduction is also needed for the limiting integrand, which
`maassJPositiveAxisTransform_eq_window` does not cover.

## What is proved

* `tendsto_maassJPositiveAxisTransform_zero_of_support_subset` -- for a continuous test
  function supported in `[a,b]` with `0 < a`, the positive-axis transform tends, as
  `r -> 0`, to the positive-axis integral of `2 * (d/dnu) J_nu(x)|_{nu=0} * phi(x) dx / x`.
* `tendsto_maassJPositiveAxisTransform_zero` -- the same conclusion under the hypothesis
  that `φ` is continuous with compact support and that every point of its topological
  support is positive.  A nonempty compact topological support attains its minimum and
  its maximum, and both points are positive by the hypothesis.

## What is not proved

No Kuznetsov identity is proved, the `K` transform is untouched, and nothing in this file
touches any estimate of Deshouillers--Iwaniec.  Test functions whose support meets the
origin are not covered: near the origin the limiting integrand behaves like
`2 * (log (x / 2) + γ) * phi(x) / x`, which is not integrable there unless `φ` vanishes
at the origin.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace GoldbachCircleToolkit
namespace KuznetsovJPositiveAxisRZero

open KuznetsovBesselTransforms
open KuznetsovJTransformRZero

/-! ## 1. From the positive axis to a compact window -/

/-- A set integral over the positive axis agrees with the set integral over a compact
window whenever the integrand vanishes outside that window and the window starts above
zero.  This is an auxiliary reduction, not a statement of the module. -/
private theorem setIntegral_Ioi_eq_setIntegral_Icc {a b : ℝ} (ha : 0 < a)
    {g : ℝ → ℂ} (hvan : ∀ x : ℝ, x ∉ Icc a b → g x = 0) :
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

/-! ## 2. The positive-axis transform on a compact window -/

/-- The positive-axis Maass `J` transform of (1.22) has a removable value at spectral
parameter zero for a continuous test function supported in a compact window bounded away
from zero. -/
theorem tendsto_maassJPositiveAxisTransform_zero_of_support_subset {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hsupp : Function.support φ ⊆ Icc a b) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJPositiveAxisTransform r hr φ else 0)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ),
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ))) := by
  have hvan : ∀ x : ℝ, x ∉ Icc a b → φ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hsupp (Function.mem_support.mpr hne))
  have hred : ∫ x in Ioi (0 : ℝ),
      (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ) =
      ∫ x in Icc a b,
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ) :=
    setIntegral_Ioi_eq_setIntegral_Icc ha fun x hx ↦ by simp [hvan x hx]
  rw [hred]
  refine (tendsto_maassJTransform_zero (a := a) (b := b) ha hφ).congr fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0
    rw [dite_eq_right (fun h : (0 : ℝ) ≠ 0 ↦ h rfl),
      dite_eq_right (fun h : (0 : ℝ) ≠ 0 ↦ h rfl)]
  · rw [dite_eq_left hr0, dite_eq_left hr0]
    have hker : ∫ x in Ioi (0 : ℝ), maassJKernel r φ x = ∫ x in Icc a b, maassJKernel r φ x :=
      setIntegral_Ioi_eq_setIntegral_Icc ha fun x hx ↦ by simp [maassJKernel, hvan x hx]
    unfold maassJPositiveAxisTransform maassJTransform
    rw [hker]

/-! ## 3. Compact support in the positive axis -/

/-- The positive-axis Maass `J` transform of (1.22) has a removable value at spectral
parameter zero for a continuous test function with compact support whose topological
support lies in the positive axis. -/
theorem tendsto_maassJPositiveAxisTransform_zero {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hpos : ∀ x ∈ tsupport φ, 0 < x) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJPositiveAxisTransform r hr φ else 0)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ),
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ))) := by
  rcases (tsupport φ).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · have hφ0 : φ = 0 := tsupport_eq_empty_iff.mp hempty
    rw [hφ0]
    have hint : ∀ r : ℝ, ∫ x in Ioi (0 : ℝ), maassJKernel r (0 : ℝ → ℂ) x = 0 := by
      intro r
      simp [maassJKernel]
    have hzero : (fun r : ℝ ↦ if hr : r ≠ 0 then
        maassJPositiveAxisTransform r hr (0 : ℝ → ℂ) else 0) = fun _ ↦ 0 := by
      funext r
      by_cases hr0 : r = 0
      · subst hr0
        rw [dite_eq_right (fun h : (0 : ℝ) ≠ 0 ↦ h rfl)]
      · rw [dite_eq_left hr0, maassJPositiveAxisTransform, hint r, smul_zero]
    rw [hzero]
    have hlim0 : ∫ x in Ioi (0 : ℝ),
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * (0 : ℝ → ℂ) x *
          ((x⁻¹ : ℝ) : ℂ) = 0 := by
      simp
    rw [hlim0]
    exact tendsto_const_nhds
  · obtain ⟨a, ha_mem, ha_min⟩ := hc.isCompact.exists_isMinOn ⟨x₀, hx₀⟩ continuousOn_id
    obtain ⟨b, _, hb_max⟩ := hc.isCompact.exists_isMaxOn ⟨x₀, hx₀⟩ continuousOn_id
    have ha : 0 < a := hpos a ha_mem
    have hsupp : Function.support φ ⊆ Icc a b := by
      intro x hx
      have hxt : x ∈ tsupport φ := subset_tsupport φ hx
      exact ⟨isMinOn_iff.mp ha_min x hxt, isMaxOn_iff.mp hb_max x hxt⟩
    exact tendsto_maassJPositiveAxisTransform_zero_of_support_subset ha hφ hsupp

end KuznetsovJPositiveAxisRZero
end GoldbachCircleToolkit
