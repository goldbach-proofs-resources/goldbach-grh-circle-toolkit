import GoldbachCircleToolkit.GaussianCubicMomentsKit

open MeasureTheory

namespace GoldbachCircleToolkit.GaussianCubicMoments

/-- Evaluate the cubic moment with the concrete real linear term `3*x`. -/
theorem cubicGaussianThreeDemo :
    (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * gaussian 3 x) =
      6 * ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (9/4)) := by
  convert moment_three_plus_quarter (3 : ℂ) using 1 <;> norm_num

/-- The centered cubic-plus-quarter Gaussian moment vanishes. -/
theorem centeredOddGaussianDemo :
    (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * Complex.exp (-(x : ℂ)^2)) = 0 := by
  simpa [gaussian] using moment_three_plus_quarter (0 : ℂ)

end GoldbachCircleToolkit.GaussianCubicMoments
