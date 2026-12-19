/- Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE. -/
import GoldbachCircleToolkit.BinaryLayerResidueKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.BinaryLayerResidue
open GoldbachCircleToolkit.BinaryWeightSplit (w Split splitZero)

/-- Composite modulus and an unbalanced layer, with the residue left arbitrary. -/
theorem compositeBinaryLayerDemo (z : ℕ) :
    ∃ x : ℕ, x < 2 ^ 21 ∧ w x = 9 ∧ x ≡ z [MOD 15] := by
  exact fullLayer (k := 4) (j := 12) (by decide) (by decide) (by decide) (by decide) z

/-- A layer witness feeds directly into the carry-free partition API. -/
theorem splitBinaryLayerDemo (z : ℕ) :
    ∃ x : ℕ, x < 2 ^ 21 ∧ x ≡ z [MOD 15] ∧ Split x 4 5 := by
  obtain ⟨x, hx, hw, hz⟩ := compositeBinaryLayerDemo z
  exact ⟨x, hx, hz, splitZero x 4 5 hw.symm⟩

/-- Unit modulus and the minimum layer at k = 0. -/
theorem unitBinaryLayerDemo : ∃ x : ℕ, x < 4 ∧ w x = 1 ∧ x ≡ 0 [MOD 1] := by
  exact balancedBase (k := 0) (by decide) (by decide) 0

/-- The two low words are 6 and 5; adding them produces a carry. -/
theorem prescribedSuffixPairDemo :
    ∃ a b : ℕ, 6 < a ∧ 5 < b ∧ a + b = 2 ^ 21 + 6 + 5 ∧
      w a = 10 ∧ w b = 11 ∧ a ≡ 6 [MOD 8] ∧ b ≡ 5 [MOD 8] ∧
      a ≡ 4 [MOD 7] ∧ b ≡ 1 [MOD 7] := by
  have h := pairAtWeights (k := 3) (t := 18) (h := 3) (r := 8) (s := 9)
    (by decide : Odd 7) (by decide) (by decide) (by decide) (by decide)
    (by decide : 6 < 2 ^ 3) (by decide : 5 < 2 ^ 3) 4 1 (by decide)
  rw [show w 6 = 2 by decide, show w 5 = 2 by decide] at h
  exact h

end GoldbachCircleToolkitExamples
