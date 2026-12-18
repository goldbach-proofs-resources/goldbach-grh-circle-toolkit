/- Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE.
Examples for the prescribed-weight and divisibility interfaces. -/
import GoldbachCircleToolkit.BinaryWeightSplitKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.BinaryWeightSplit

/-- Both budgets on the same input. -/
theorem binaryWeightBudgetDemo : Split 22 1 2 ∧ Split 22 2 2 := by
  refine ⟨splitZero _ _ _ (by decide), splitOne _ _ _ ?_ (by decide) (by decide) (by decide)⟩
  intro k hk
  by_cases h : k ≤ 4
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
    omega

/-- The weight threshold is attained, and one extra trailing bit is impossible. -/
theorem binaryWeightBoundaryDemo : w 12+w 20 ≤ 4 ∧ ¬ (w 12+w 20 ≤ 3) := by
  exact ⟨(trailingIff (B := 3) (d := 2) (by decide : 0 < 12) (by decide : 0 < 20)
    (by decide)).mpr (by decide), fun h => (by decide : ¬ 2^3 ∣ 12)
      ((trailingIff (B := 2) (d := 3) (by decide : 0 < 12) (by decide : 0 < 20)
        (by decide)).mp h)⟩

/-- Use a factorial period and slope four; no large numeral expansion is needed. -/
theorem binaryWeightAffineDemo {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : x+y=2^(3+Nat.factorial 31)) (hw : w x+w y ≤ 4) : ¬ (4*x+1).Prime := by
  apply affineComposite (B := 3) (d := Nat.factorial 31) (by decide) (by decide)
    (Nat.factorial_pos _) _ hx hy he hw
  intro r hr hl
  exact Nat.dvd_factorial hr (by omega)

end GoldbachCircleToolkitExamples
