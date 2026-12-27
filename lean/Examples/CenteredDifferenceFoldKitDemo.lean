/-
Copyright (c) 2026 Goldbach community contributors. Released under Apache 2.0 as described in LICENSE.

End-to-end example for `GoldbachCircleToolkit.CenteredDifferenceFoldKit`.
-/
import GoldbachCircleToolkit.CenteredDifferenceFoldKit

open GoldbachCircleToolkit.CenteredDifferenceFold

/-- The four-variable centered difference fold vanishes on the simplex. -/
theorem centeredDifferenceFoldDemo (x1 x2 x3 x4 : ℝ) (_h : x1 + x2 + x3 + x4 = 1) :
    bRaw [x1, x2, x3, x4] = 0 := by
  apply bRaw_even_zero
  · simp
  · simp

/-- On two shifts summing to one the fold is the elementary symmetric product. -/
theorem centeredDifferenceFoldDemoTwo (x1 x2 : ℝ) (h : x1 + x2 = 1) :
    bRaw [x1, x2] = 4 * x1 * x2 :=
  bRaw_two x1 x2 h
