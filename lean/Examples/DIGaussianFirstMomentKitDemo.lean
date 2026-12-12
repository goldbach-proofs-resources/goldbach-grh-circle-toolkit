import GoldbachCircleToolkit.DIGaussianFirstMomentKit

/-!
# Worked example for `DIGaussianFirstMomentKit`

Concrete instances of the Gaussian first moment quoted on DI p. 260.  The
instance `a = 1` of the general theorem is
`∫ x, x e^{-x²} sin(ω x) = (ω/2) √π e^{-ω²/4}`.  The module does not prove (5.6),
(5.7) or the hybrid large sieve (5.5) of Deshouillers--Iwaniec, and the formula
itself is quoted by them from Gradshteyn--Ryzhik, p. 214.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIGaussianFirstMoment

/-- The Gaussian first moment, restated with the repository names written out in
full. -/
theorem integral_mul_exp_neg_mul_sq_mul_sinDemo {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) * Real.sin (ω * x) =
      ω / (2 * a) * Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) :=
  integral_mul_exp_neg_mul_sq_mul_sin ha ω

/-- The instance `a = 1` of the general theorem. -/
theorem integral_mul_exp_neg_sq_mul_sinDemo (ω : ℝ) :
    ∫ x : ℝ, x * Real.exp (-x ^ 2) * Real.sin (ω * x) =
      ω / 2 * Real.sqrt Real.pi * Real.exp (-ω ^ 2 / 4) := by
  have h := integral_mul_exp_neg_mul_sq_mul_sin (a := 1) (by norm_num) ω
  simpa only [neg_one_mul, mul_one, div_one] using h

/-- The printed line of p. 260, restated with the repository names written in
full. -/
theorem integral_mul_exp_neg_sq_div_mul_sinDemo {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    ∫ t : ℝ, t * Real.exp (-(t / K) ^ 2) * Real.sin (2 * t * ξ) =
      Real.sqrt Real.pi * K ^ 3 * ξ * Real.exp (-(ξ * K) ^ 2) :=
  integral_mul_exp_neg_sq_div_mul_sin hK ξ

end GoldbachCircleToolkitExamples
