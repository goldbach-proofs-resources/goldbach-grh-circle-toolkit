import GoldbachCircleToolkit.LogPartialFractionsKit

namespace GoldbachCircleToolkitExamples.LogPartialFractions
open GoldbachCircleToolkit.LogPartialFractions

theorem integralFromOneToTwo :
    (∫ u in (1 : ℝ)..2, 1 / (u * (4-u))) = Real.log 3 / 4 := by
  rw [integral_inv_mul_sub (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.log_one]

end GoldbachCircleToolkitExamples.LogPartialFractions
