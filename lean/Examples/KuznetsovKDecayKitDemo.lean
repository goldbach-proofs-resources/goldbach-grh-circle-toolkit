import GoldbachCircleToolkit.KuznetsovKDecayKit

/-!
# Worked example for `KuznetsovKDecayKit`

A concrete restatement of the spectral estimate for the windowed Maass K
transform on a fixed positive compact window.  The estimate combines the sharp
order-parameter decay of the imaginary-order modified Bessel kernel proved in
`BesselKImaginaryOrderSharpDecayKit` with the definition of `maassKTransform` in
`KuznetsovBesselTransformsKit`.  The example does not prove the Kuznetsov trace
formula, the removable value at `r = 0`, either Kuznetsov identity, any estimate
of Deshouillers--Iwaniec, or any step of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open MeasureTheory Set
open GoldbachCircleToolkit.KuznetsovBesselTransforms

/-- For `0 < a` and `3 * b ≤ 2 * |r|`, the windowed Maass K transform satisfies
`‖maassKTransform r φ a b‖ ≤ (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
(24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))) * ∫ x in Icc a b, ‖φ x‖ / x`. -/
theorem norm_maassKTransform_le_of_three_mulDemo
    {r a b : ℝ} (ha : 0 < a) (hb : 3 * b ≤ 2 * |r|) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassKTransform r φ a b‖ ≤
      (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) *
        (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))) * ∫ x in Icc a b, ‖φ x‖ / x :=
  norm_maassKTransform_le_of_three_mul ha hb hφ

end GoldbachCircleToolkitExamples
