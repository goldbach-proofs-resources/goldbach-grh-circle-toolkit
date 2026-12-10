import Mathlib
import GoldbachCircleToolkit.DimensionlessSupremumKit

open GoldbachCircleToolkit

/-- 端到端：把两条上确界界与 rpow 桥接串起来用。 -/
theorem dimensionlessSupremumDemo (t : ℝ) (ht : 0 < t) :
    (Real.sqrt t + 2 * Real.sqrt 2) * (1 + Real.log (6 + t)) / (1 + t) ≤ 25 / 3
      ∧ Real.sqrt t * Real.sqrt (Real.sqrt t) = (Real.sqrt t) ^ (3/2 : ℝ) := by
  refine ⟨hstat_sup_bound ht, ?_⟩
  exact mul_sqrt_eq_rpow (Real.sqrt_nonneg t)
