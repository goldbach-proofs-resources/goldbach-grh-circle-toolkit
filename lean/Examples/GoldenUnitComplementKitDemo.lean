/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.GoldenUnitComplementKit

/-!
# Worked examples for `GoldenUnitComplementKit`

The golden order is `ℤ[φ]` with `φ² = 1 + φ`.  The demos apply the norm criterion
and the complete unit-complement classification.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.GoldenUnits

/-- The norm of `a + bφ` in the golden order. -/
theorem goldenUnitComplementNormDemo (a b : ℤ) :
    QuadraticAlgebra.norm (⟨a, b⟩ : G) = a * a + a * b - b * b :=
  norm_mk a b

/-- The full iff classification of golden-order units whose complement is a unit. -/
theorem goldenUnitComplementDemo (u : G) :
    (IsUnit u ∧ IsUnit (1 - u)) ↔
      (u = ⟨-1, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨0, 1⟩ ∨
        u = ⟨1, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨2, -1⟩) :=
  classification u

/-- `2 - φ` is one of the six classified units and so is `1 - (2 - φ) = φ - 1`. -/
theorem goldenUnitComplementWitnessDemo :
    IsUnit (⟨2, -1⟩ : G) ∧ IsUnit (1 - ⟨2, -1⟩ : G) :=
  (classification ⟨2, -1⟩).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

end GoldbachCircleToolkitExamples
