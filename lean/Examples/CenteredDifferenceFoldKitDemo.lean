/-
Copyright (c) 2026 Goldbach community contributors. Released under Apache 2.0 as described in LICENSE.

End-to-end example for `GoldbachCircleToolkit.CenteredDifferenceFoldKit`.
-/
import GoldbachCircleToolkit.CenteredDifferenceFoldKit

open GoldbachCircleToolkit.CenteredDifferenceFold

/-- The four-variable centered difference fold vanishes. -/
theorem centeredDifferenceFoldDemo (x1 x2 x3 x4 : ℝ) :
    bRaw [x1, x2, x3, x4] = 0 := by
  apply bRaw_even_zero
  · simp
  · simp

/-- On any two shifts the fold is four times their product. -/
theorem centeredDifferenceFoldDemoTwo (x1 x2 : ℝ) :
    bRaw [x1, x2] = 4 * x1 * x2 :=
  bRaw_two x1 x2
