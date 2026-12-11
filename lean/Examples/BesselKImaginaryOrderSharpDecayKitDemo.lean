import GoldbachCircleToolkit.BesselKImaginaryOrderSharpDecayKit

/-!
# Worked example for `BesselKImaginaryOrderSharpDecayKit`

Concrete restatements of the sharp order-parameter decay estimate for the
imaginary-order modified Bessel function, proved by a horizontal contour shift
followed by a van der Corput estimate in the companion module.  The estimate is
stated for the real integral model `imaginaryOrderValue τ x = ∫ t in (0, ∞),
Real.exp (-x * Real.cosh t) * Real.cos (τ * t)` of `ModifiedBesselKKit`.  The
example does not prove the Kuznetsov trace formula, the removable value at
`r = 0`, either Kuznetsov identity, any estimate of Deshouillers--Iwaniec, or
any step of the hybrid large sieve.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.BesselK
open GoldbachCircleToolkit.BesselKSharp

/-- For `0 < x` and `3 * x ≤ |τ|`, the imaginary-order value satisfies
`|K_{iτ}(x)| ≤ Real.exp (-|τ| * Real.pi / 2) * (24 / Real.sqrt |τ| + 15 / |τ|)`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_abs_pi_halfDemo
    {τ x : ℝ} (hx : 0 < x) (hτ : 3 * x ≤ |τ|) :
    |imaginaryOrderValue τ x| ≤
      Real.exp (-|τ| * Real.pi / 2) * (24 / Real.sqrt |τ| + 15 / |τ|) :=
  abs_imaginaryOrderValue_le_exp_neg_abs_pi_half hx hτ

/-- With `τ = 2 * r` and `3 * x ≤ 2 * |r|`, the value satisfies
`|K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))`. -/
theorem abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_halfDemo
    {r x : ℝ} (hx : 0 < x) (hr : 3 * x ≤ 2 * |r|) :
    |imaginaryOrderValue (2 * r) x| ≤
      Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)) :=
  abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half hx hr

end GoldbachCircleToolkitExamples
