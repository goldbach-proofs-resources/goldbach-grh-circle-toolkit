import GoldbachCircleToolkit.AdjacentVarianceKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- The bound is attained: on `{0, 1}` with values `3` and `4`, the mean is
`7 / 2` and the population variance is exactly `1 / 4`. -/
theorem adjacentVarianceKitDemo :
    AdjacentVariance.finVariance ({0, 1} : Finset ℕ)
        (fun x => if x = 0 then (3 : ℝ) else 4) = 1 / 4 := by
  unfold AdjacentVariance.finVariance
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- The general two-point bound at work on `{0, 1, 2, 3}`: values `3` and `4`
give variance at most `1 / 4`. -/
theorem adjacentVarianceKitBoundDemo :
    AdjacentVariance.finVariance (Finset.range 4)
        (fun x : ℕ => if x < 2 then (3 : ℝ) else 4) ≤ 1 / 4 := by
  refine AdjacentVariance.finVariance_le_quarter_of_adjacent _ _ 3 (by decide) ?_
  intro x hx
  simp only [Finset.mem_range] at hx
  split_ifs with h
  · left
    rfl
  · right
    norm_num

end GoldbachCircleToolkitExamples
