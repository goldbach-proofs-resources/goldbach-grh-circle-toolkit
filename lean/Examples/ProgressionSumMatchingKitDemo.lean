import GoldbachCircleToolkit.ProgressionSumMatchingKit

/-! With target sums 6 and 8, six edges split into matchings of sizes two and four. -/

namespace GoldbachCircleToolkit.ProgressionSumMatchingKitDemo

open ProgressionSumMatchingKit

def left : Finset ℕ := {0, 1, 2, 3}
def right : Finset ℕ := {4, 5, 6, 7}

theorem cap : Degrees 6 2 2 2 left right := by
  constructor <;> decide

theorem total : (edges 6 2 2 left right).card = 6 := by
  rw [by_target (by decide : 0 < 2)]
  decide

theorem classes : (batch 6 2 2 2 left right 0).card = 2 ∧
    (batch 6 2 2 2 left right 1).card = 4 := by
  decide

theorem four : Matching (batch 6 2 2 2 left right 1) ∧
    (batch 6 2 2 2 left right 1).card = 4 :=
  ⟨matching cap 1, classes.2⟩

end GoldbachCircleToolkit.ProgressionSumMatchingKitDemo
