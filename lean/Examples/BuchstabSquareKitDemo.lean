/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BuchstabSquareKit

open GoldbachCircleToolkit.BuchstabSquare

namespace GoldbachCircleToolkitExamples

/-- The squared Buchstab-layer constant is trapped between the two kit rationals. -/
theorem buchstabSquareDemo :
    (1.01017 : ℝ) < (Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3) ^ 2 ∧
      (Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3) ^ 2 < (1.01070 : ℝ) :=
  ⟨buchstab_sq_gt, buchstab_sq_lt⟩

end GoldbachCircleToolkitExamples
