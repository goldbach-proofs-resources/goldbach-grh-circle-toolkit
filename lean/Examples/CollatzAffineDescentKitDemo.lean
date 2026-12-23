/-
Copyright (c) 2026 StudyingFather. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CollatzAffineDescentKit

namespace GoldbachCircleToolkit.CollatzAffine

/-- Every number congruent to one modulo four and greater than one
first drops at step two. The representative follows 5 → 8 → 4. -/
theorem firstDescentDemo (q : ℕ) :
    step^[2] (5 + 4 * q) = 4 + 3 * q ∧ FirstDescent (5 + 4 * q) 2 := by
  exact ⟨iterate_dyadic 5 2 q, (first_descent_iff 5 2).mpr (by decide) q⟩

/-- Including the starting value one prevents a uniform strict drop. -/
theorem strictBoundaryDemo : ¬ ∀ q, FirstDescent (1 + 4 * q) 2 := by
  intro h
  have hlt := ((first_descent_iff 1 2).mp h).1.1
  exact Nat.lt_irrefl 1 hlt

/-- The representative returns to one, but the smaller slope prevents
the same lower bound from holding throughout the progression. -/
theorem slopeBoundaryDemo : ¬ ∀ q, 1 + 4 * q ≤ step^[2] (1 + 4 * q) := by
  intro h
  have hs := ((no_drop_iff 1 (Nat.le_refl 2)).mp h).2
  exact (by decide : ¬ (4 : ℕ) ≤ 3) hs

end GoldbachCircleToolkit.CollatzAffine
