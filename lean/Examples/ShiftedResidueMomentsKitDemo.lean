import GoldbachCircleToolkit.ShiftedResidueMomentsKit

/-!
# Fourth moment for two signed residue indicators

Contributed by lmhy006 under Apache-2.0.
-/

namespace GoldbachCircleToolkit.Examples

open Finset GoldbachCircleToolkit.ShiftedResidueMoments

/-- The homogeneous majorant on six points has one double hit and three single hits. -/
theorem shiftedResidueMomentsDemo (a : ℕ → ℕ) {b : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ico b (b + 6)) :
    (∑ n ∈ S, ‖residueSum ({2, 3} : Finset ℕ) id a
      (fun i => if i = 2 then (-1 : ℝ) else 1) n‖ ^ 4) ≤ 19 := by
  refine (norm_moment_le_range ({2, 3} : Finset ℕ) id a
    (fun i => if i = 2 then (-1 : ℝ) else 1) 4 hS).trans ?_
  norm_num [sum_range_succ, residueSum, sum_filter, Nat.ModEq, Real.norm_eq_abs]

end GoldbachCircleToolkit.Examples
