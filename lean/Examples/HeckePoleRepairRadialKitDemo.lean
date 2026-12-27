import GoldbachCircleToolkit.HeckePoleRepairRadialKit

/-!
End-to-end demo for `HeckePoleRepairRadialKit`: exercises the unconditional radial
neighbour-sufficiency reduction `Radial.goal_of_neighbours`.
-/

namespace GoldbachCircleToolkitExamples.HeckePoleRepairRadial

open GoldbachCircleToolkit.HeckePoleLong

/-- Unconditional reduction from paired-fibre radial readiness to `GoalAt n`. -/
theorem heckePoleGoalOfNeighboursDemo {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ HeckeShadow.central n, n - p ∈ HeckeShadow.central n →
      HeckeShadow.Radial.ready n (HeckeShadow.Radial.fibre n p) ∨
        HeckeShadow.Radial.ready n (HeckeShadow.Radial.fibre n (n - p))) :
    HeckeShadow.GoalAt n :=
  HeckeShadow.Radial.goal_of_neighbours hn h

end GoldbachCircleToolkitExamples.HeckePoleRepairRadial
