import Mathlib
import GoldbachCircleToolkit.OddModulusDoublingMixingKit

open GoldbachCircleToolkit.OddModulusDoublingMixing

/-- End-to-end worked example of `OddModulusDoublingMixingKit` on the composite odd modulus
    `M = 15` with the doubling-invariant orbit `{1, 2, 4, 8} ⊆ ZMod 15`. -/
theorem oddModulusDoublingMixingKitDemo :
    let S : Finset (ZMod 15) := {1, 2, 4, 8}
    ((shiftArc (1 : ZMod 15) S).card : ℝ) ≤
      (S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (15 : ℝ)) / ((Nat.log 2 15 + 1 : ℕ) : ℝ)) := by
  intro S
  have hinv : doublingInvariant S := by
    intro x hx
    fin_cases hx <;> decide
  exact doubling_invariant_arc_le_log_gap (M := 15) ⟨7, rfl⟩ (by decide) hinv

/-- Worked example of the unconditional boundary lower bound for any odd modulus `M >= 3`. -/
theorem oddModulusDoublingMixingKitDemoGeneral {M : ℕ} [NeZero M]
    (hM_odd : Odd M) (hM3 : 3 ≤ M) {S : Finset (ZMod M)} (hinv : doublingInvariant S) :
    ((shiftArc 1 S).card : ℝ) ≤
      (S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (M : ℝ)) / ((Nat.log 2 M + 1 : ℕ) : ℝ)) :=
  doubling_invariant_arc_le_log_gap hM_odd hM3 hinv
