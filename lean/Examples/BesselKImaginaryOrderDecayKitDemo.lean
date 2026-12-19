import GoldbachCircleToolkit.BesselKImaginaryOrderDecayKit

/-!
# Worked example for `BesselKImaginaryOrderDecayKit`

Concrete restatements of the exponential decay estimate for the imaginary-order
modified Bessel function, proved by a horizontal contour shift in the companion
module.  The estimate is stated for the real integral model
`imaginaryOrderValue τ x = ∫ t in (0, ∞), Real.exp (-x * Real.cosh t) *
Real.cos (τ * t)` of `ModifiedBesselKKit`.  The example does not prove the
Kuznetsov trace formula, the removable value at `r = 0`, either Kuznetsov
identity, any estimate of Deshouillers--Iwaniec, or any step of the hybrid large
sieve.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.BesselK

/-- For `0 < x`, `0 ≤ τ` and `0 < a < π/2`, the imaginary-order value satisfies
`|K_{iτ}(x)| ≤ Real.exp (-τ * a) * K_0(x * Real.cos a)`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_mul_value_zeroDemo
    {τ x a : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ) (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    |imaginaryOrderValue τ x| ≤ Real.exp (-τ * a) * value 0 (x * Real.cos a) :=
  abs_imaginaryOrderValue_le_exp_neg_mul_value_zero hx hτ ha0 ha1

/-- The same estimate for every real order parameter, with `|τ|` in place of
`τ`. -/
theorem abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zeroDemo
    {τ x a : ℝ} (hx : 0 < x) (ha0 : 0 < a) (ha1 : a < Real.pi / 2) :
    |imaginaryOrderValue τ x| ≤ Real.exp (-|τ| * a) * value 0 (x * Real.cos a) :=
  abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero hx ha0 ha1

end GoldbachCircleToolkitExamples
