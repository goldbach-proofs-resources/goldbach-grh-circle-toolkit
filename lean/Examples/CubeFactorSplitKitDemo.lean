/- Copyright (c) 2026 ftxj. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CubeFactorSplitKit

namespace GoldbachCircleToolkitExamples.CubeFactorSplitKit

open GoldbachCircleToolkit.CubeFactorSplitKit

/-- The least factor of 15 lies exactly on the cube threshold for N = 27. -/
theorem cube_boundary_demo : HasSmall 27 15 := by
  have pair := ordered_eq (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    (by decide) (by decide : 3 * 5 = 15)
  have least : Nat.minFac 15 = 3 := (congrArg Prod.fst pair).symm
  apply (small_iff (by decide : 2 ≤ 15)).mpr
  rw [least]
  decide

/-- The unique large pair for 9 below 10 has two equal entries. -/
theorem square_demo : LargePair 10 3 9 (3, 3) ∧ ∃! u, LargePair 10 3 9 u := by
  have h : LargePair 10 3 9 (3, 3) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨h, (3, 3), h, fun _ hu => hu.eq_min_pair.trans h.eq_min_pair.symm⟩

/-- Both copies of 3 contribute, while the first entry 5 carries zero weight. -/
theorem repeated_positions_demo :
    hits 64 3 3 5 = 2 ∧ ((orders 3 3 5).map (weight 64)).sum = 1 :=
  ⟨by decide, weight_sum_of_product_le (by decide)⟩

end GoldbachCircleToolkitExamples.CubeFactorSplitKit
