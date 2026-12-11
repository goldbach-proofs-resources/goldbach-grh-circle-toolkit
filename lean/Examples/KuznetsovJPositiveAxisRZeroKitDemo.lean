import GoldbachCircleToolkit.KuznetsovJPositiveAxisRZeroKit

/-!
# Worked example for `KuznetsovJPositiveAxisRZeroKit`

Concrete restatements of the removable value at spectral parameter zero of the positive-axis
Maass `J` transform of (1.22) for a tent-shaped test function on a compact window bounded
away from zero.  The first restatement uses the window form of the hypothesis; the second
uses compact support together with positivity of the topological support.  The example does
not prove the Kuznetsov trace formula, either Kuznetsov identity, the `K` transform, any
estimate of Deshouillers--Iwaniec, or any step of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set Filter
open scoped Topology
open GoldbachCircleToolkit.KuznetsovBesselTransforms
open GoldbachCircleToolkit.KuznetsovJPositiveAxisRZero

/-- The tent test function on the window `[a,b]`, cast to the complex numbers. -/
private noncomputable def tentTest (a b : ℝ) (x : ℝ) : ℂ :=
  ((max 0 (min (x - a) (b - x)) : ℝ) : ℂ)

private theorem continuous_tentTest (a b : ℝ) : Continuous (tentTest a b) := by
  unfold tentTest
  exact Complex.continuous_ofReal.comp
    (continuous_const.max ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id)))

private theorem support_tentTest_subset (a b : ℝ) :
    Function.support (tentTest a b) ⊆ Icc a b := by
  intro x hx
  by_contra hxnot
  have hxnot' : ¬(a ≤ x ∧ x ≤ b) := hxnot
  have hx0 : tentTest a b x = 0 := by
    unfold tentTest
    rcases not_and_or.mp hxnot' with h1 | h2
    · have hlt : x - a < 0 := sub_neg.mpr (not_le.mp h1)
      have hmin : min (x - a) (b - x) < 0 := lt_of_le_of_lt (min_le_left _ _) hlt
      have hmax : max 0 (min (x - a) (b - x)) = 0 := max_eq_left hmin.le
      simp [hmax]
    · have hlt : b - x < 0 := sub_neg.mpr (not_le.mp h2)
      have hmin : min (x - a) (b - x) < 0 := lt_of_le_of_lt (min_le_right _ _) hlt
      have hmax : max 0 (min (x - a) (b - x)) = 0 := max_eq_left hmin.le
      simp [hmax]
  exact hx hx0

private theorem hasCompactSupport_tentTest (a b : ℝ) : HasCompactSupport (tentTest a b) :=
  IsCompact.of_isClosed_subset (isCompact_Icc (a := a) (b := b))
    (isClosed_tsupport (tentTest a b))
    (closure_minimal (support_tentTest_subset a b) isClosed_Icc)

private theorem pos_of_mem_tsupport_tentTest (a b : ℝ) (ha : 0 < a) :
    ∀ x ∈ tsupport (tentTest a b), 0 < x := by
  intro x hx
  have hxab : x ∈ Icc a b :=
    closure_minimal (support_tentTest_subset a b) isClosed_Icc hx
  exact lt_of_lt_of_le ha hxab.1

/-- For the tent test function on a compact positive window, the positive-axis Maass `J`
transform of (1.22) tends, as `r -> 0`, to the positive-axis integral of
`2 * (d/dnu) J_nu(x)|_{nu = 0} * phi(x) dx / x`. -/
theorem tendsto_maassJPositiveAxisTransform_zero_tentDemo {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then
        maassJPositiveAxisTransform r hr (tentTest a b)
      else 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ),
        (2 * deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) 0) * tentTest a b x *
          ((x⁻¹ : ℝ) : ℂ))) :=
  tendsto_maassJPositiveAxisTransform_zero_of_support_subset ha (continuous_tentTest a b)
    (support_tentTest_subset a b)

/-- The same limit, obtained from the compact-support form of the hypothesis. -/
theorem tendsto_maassJPositiveAxisTransform_zero_compactDemo {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then
        maassJPositiveAxisTransform r hr (tentTest a b)
      else 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ),
        (2 * deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) 0) * tentTest a b x *
          ((x⁻¹ : ℝ) : ℂ))) :=
  tendsto_maassJPositiveAxisTransform_zero (continuous_tentTest a b)
    (hasCompactSupport_tentTest a b) (pos_of_mem_tsupport_tentTest a b ha)

end GoldbachCircleToolkitExamples
