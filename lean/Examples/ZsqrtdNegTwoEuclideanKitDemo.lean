/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.ZsqrtdNegTwoEuclideanKit

/-!
# Worked examples for `ZsqrtdNegTwoEuclideanKit`

The norm in `Z[√-2]` is `x² + 2y²`, and every division by a nonzero element
admits a remainder of strictly smaller absolute norm.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ZsqrtdNegTwoEuclidean

/-- The norm of `x + y√-2` is `x² + 2y²`. -/
theorem zsqrtdNegTwoEuclideanNormDemo (x y : ℤ) :
    Zsqrtd.norm (⟨x, y⟩ : Zsqrtd (-2)) = x * x + 2 * y * y :=
  norm_mk x y

/-- Every nonzero divisor admits a quotient and a norm-decreasing remainder. -/
theorem zsqrtdNegTwoEuclideanDemo (z w : Zsqrtd (-2)) (hw : w ≠ 0) :
    ∃ q r : Zsqrtd (-2), z = q * w + r ∧ r.norm.natAbs < w.norm.natAbs :=
  div_remainder z w hw

/-- A concrete unit division: dividing `3 + 4√-2` by `1 + √-2` decreases the norm. -/
theorem zsqrtdNegTwoEuclideanUnitDemo :
    ∃ q r : Zsqrtd (-2),
      (⟨3, 4⟩ : Zsqrtd (-2)) = q * ⟨1, 1⟩ + r ∧
        r.norm.natAbs < (Zsqrtd.norm (⟨1, 1⟩ : Zsqrtd (-2))).natAbs :=
  div_remainder ⟨3, 4⟩ ⟨1, 1⟩ (by decide)

end GoldbachCircleToolkitExamples
