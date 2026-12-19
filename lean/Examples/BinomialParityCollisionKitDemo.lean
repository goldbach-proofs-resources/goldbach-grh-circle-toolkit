import GoldbachCircleToolkit.BinomialParityCollisionKit

open scoped BigOperators

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.BinomialParityCollision

/-- The collision probability for the counts from two independent sets of three fair trials
is bounded above by one half. -/
theorem binomialParityCollisionKitDemo :
    (∑ k ∈ Finset.range 4, (mass 3 (1 / 2 : ℝ) k) ^ 2) ≤ (1 / 2 : ℝ) := by
  calc
    _ ≤ (1 + (1 - 2 * (1 / 2 : ℝ)) ^ (2 * 3 : ℕ)) / 2 :=
      collision_le 3 (1 / 2) (by norm_num) (by norm_num)
    _ = _ := by norm_num

end GoldbachCircleToolkitExamples
