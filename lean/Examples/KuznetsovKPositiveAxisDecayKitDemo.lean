import GoldbachCircleToolkit.KuznetsovKPositiveAxisDecayKit

/-!
# Worked example for `KuznetsovKPositiveAxisDecayKit`

Concrete restatements of the spectral estimate for the continuous-spectrum transform of
Deshouillers--Iwaniec (1.23), for a tent test function supported in the compact window
`[1,2]`.  The window estimate is instantiated at spectral parameter `r = 1`, a case that
the restriction `3 * b ≤ 2 * |r|` of
`KuznetsovKDecayKit.norm_maassKTransform_le_of_three_mul` excludes, and the positive-axis
estimate is instantiated for every `1 ≤ |r|`.  The example does not prove the Kuznetsov
trace formula, either Kuznetsov identity, the `J` transform, any estimate of
Deshouillers--Iwaniec, or any step of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set
open GoldbachCircleToolkit.KuznetsovBesselTransforms
open GoldbachCircleToolkit.KuznetsovKPositiveAxisDecay

/-- The tent test function on the window `[1,2]`, cast to the complex numbers. -/
private noncomputable def kWindowTest (x : ℝ) : ℂ :=
  ((max 0 (min (x - 1) (2 - x)) : ℝ) : ℂ)

private theorem continuous_kWindowTest : Continuous kWindowTest := by
  unfold kWindowTest
  exact Complex.continuous_ofReal.comp
    (continuous_const.max ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id)))

private theorem kWindowTest_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Icc 1 2) :
    kWindowTest x = 0 := by
  have hmin : min (x - 1) (2 - x) ≤ 0 := by
    by_cases h1 : x < 1
    · exact (min_le_left (x - 1) (2 - x)).trans (by linarith)
    · have h2 : 2 < x := by
        have hx1 : 1 ≤ x := le_of_not_gt h1
        have hx2 : ¬ x ≤ 2 := fun h ↦ hx ⟨hx1, h⟩
        exact lt_of_not_ge hx2
      exact (min_le_right (x - 1) (2 - x)).trans (by linarith)
  have hmax : max 0 (min (x - 1) (2 - x)) = 0 := max_eq_left hmin
  simp [kWindowTest, hmax]

private theorem support_kWindowTest : Function.support kWindowTest ⊆ Icc 1 2 := by
  intro x hx
  by_contra hxout
  exact hx (kWindowTest_eq_zero_of_not_mem hxout)

/-- The spectral estimate for the windowed transform of (1.23) on the window `[1,2]`,
for every `1 ≤ |r|`.  This instantiates
`KuznetsovKPositiveAxisDecay.norm_maassKTransform_le_of_one_le_abs`, which imposes no relation
between the window and the spectral parameter. -/
theorem norm_maassKTransform_le_windowDemo {r : ℝ} (hr : 1 ≤ |r|) :
    ‖maassKTransform r kWindowTest 1 2‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
        ∫ x in Icc 1 2, ‖kWindowTest x‖ / x :=
  norm_maassKTransform_le_of_one_le_abs hr (by norm_num) continuous_kWindowTest

/-- The same windowed estimate at spectral parameter `r = 1`, where the window `[1,2]`
lies outside the range `3 * b ≤ 2 * |r|` covered by
`KuznetsovKDecayKit.norm_maassKTransform_le_of_three_mul`. -/
theorem norm_maassKTransform_le_one_windowDemo :
    ‖maassKTransform 1 kWindowTest 1 2‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * Real.pi)) *
        (24 / Real.sqrt 2 + 15 / 2 + Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
        ∫ x in Icc 1 2, ‖kWindowTest x‖ / x := by
  have hr : 1 ≤ |(1 : ℝ)| := by norm_num
  have h := norm_maassKTransform_le_of_one_le_abs (r := 1) (a := 1) (b := 2) hr (by norm_num)
    continuous_kWindowTest
  simpa [abs_one] using h

/-- The spectral estimate for the positive-axis transform of (1.23) for the tent test
function on `[1,2]` and every `1 ≤ |r|`.  This instantiates
`KuznetsovKPositiveAxisDecay.norm_maassKPositiveAxisTransform_le`. -/
theorem norm_maassKPositiveAxisTransform_le_windowDemo {r : ℝ} (hr : 1 ≤ |r|) :
    ‖maassKPositiveAxisTransform r kWindowTest‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) +
          Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) *
        ∫ x in Icc 1 2, ‖kWindowTest x‖ / x :=
  norm_maassKPositiveAxisTransform_le hr (by norm_num) continuous_kWindowTest
    support_kWindowTest

end GoldbachCircleToolkitExamples
