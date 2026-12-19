import GoldbachCircleToolkit.ChebyshevThetaKit

namespace GoldbachCircleToolkitExamples

open Filter
open scoped Topology
open GoldbachCircleToolkit.ChebyshevTheta

/-- The increment at `5` is `log 5`, since `5` is prime. -/
theorem chebyshevThetaIncrementDemo : theta 5 - theta 4 = Real.log 5 := by
  rw [theta_sub_theta_pred]
  norm_num

/-- `⌊3 n⌋ / n → 3`. -/
theorem chebyshevThetaFloorDemo :
    Tendsto (fun n : ℕ => (Nat.floor (3 * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (nhds 3) :=
  tendsto_floor_mul_div 3 (by norm_num)

/-- The logarithmic growth rate is negligible compared to the square root. -/
theorem chebyshevThetaLogDemo :
    Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
  tendsto_log_two_div_sqrt

/-- The kit's discrete `theta` is Mathlib's `Chebyshev.theta` at natural arguments. -/
theorem chebyshevThetaBridgeDemo (n : ℕ) : theta n = Chebyshev.theta (n : ℝ) :=
  theta_eq_chebyshev_theta n

/-- The floor form of the bridge. -/
theorem chebyshevThetaFloorBridgeDemo (x : ℝ) : theta (Nat.floor x) = Chebyshev.theta x :=
  theta_floor_eq_chebyshev_theta x

end GoldbachCircleToolkitExamples
