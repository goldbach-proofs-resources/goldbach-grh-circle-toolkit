/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Numerical instances for the eight public theorems of
`GoldbachCircleToolkit.FixedPointRoundKit`.
-/
import Mathlib
import GoldbachCircleToolkit.FixedPointRoundKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.FixedPointRound

/-- The coefficient function `[1, 0, 0, ...]` of the Horner demo. -/
private def hornerCoeff : ℕ → ℝ :=
  fun j => if j = 0 then 1 else 0

/-- The exact recurrence values `[1, 0, 0, ...]` of the Horner demo. -/
private def hornerExact : ℕ → ℝ :=
  fun j => if j = 0 then 1 else 0

/-- The approximate recurrence values `[5/4, 1/4, 0, ...]` of the Horner demo. -/
private noncomputable def hornerApprox : ℕ → ℝ :=
  fun j => if j = 0 then 5 / 4 else if j = 1 then 1 / 4 else 0

/-- `abs_roundQuot_sub`: `roundQuot 7 10 = 1` is within `1 / 2` of `7 / 10`. -/
example : |(roundQuot 7 10 : ℝ) - (7 : ℝ) / 10| ≤ 1 / 2 := by
  exact abs_roundQuot_sub 7 (by norm_num)

/-- `mulRound_error`: the rounded product `3 * 4 = 12` over `q = 10` has error at most
`1 / 20`. -/
example : |decode 10 (mulRound 10 3 4) - decode 10 3 * decode 10 4| ≤ 1 / 20 := by
  have h := mulRound_error 3 4 (by norm_num) (q := 10)
  exact h.trans_eq (by norm_num)

/-- `QComplex.decode_add`: `⟨3, 4⟩ + ⟨5, 6⟩ = ⟨8, 10⟩`, and decoding commutes with the sum. -/
example : QComplex.toComplex 10 (⟨8, 10⟩ : QComplex) =
    QComplex.toComplex 10 ⟨3, 4⟩ + QComplex.toComplex 10 ⟨5, 6⟩ := by
  exact QComplex.decode_add 10 ⟨3, 4⟩ ⟨5, 6⟩

/-- `QComplex.decode_sub`: `⟨5, 6⟩ - ⟨3, 4⟩ = ⟨2, 2⟩`, and decoding commutes with the
difference. -/
example : QComplex.toComplex 10 (⟨2, 2⟩ : QComplex) =
    QComplex.toComplex 10 ⟨5, 6⟩ - QComplex.toComplex 10 ⟨3, 4⟩ := by
  exact QComplex.decode_sub 10 ⟨5, 6⟩ ⟨3, 4⟩

/-- `QComplex.mul_error`: the rounded product of `⟨3, 4⟩` and `⟨5, 6⟩` over `q = 100` has
error at most `1 / 50`. -/
example :
    ‖QComplex.toComplex 100 ((⟨3, 4⟩ : QComplex).mul 100 ⟨5, 6⟩) -
        QComplex.toComplex 100 ⟨3, 4⟩ * QComplex.toComplex 100 ⟨5, 6⟩‖ ≤ 1 / 50 := by
  have h := QComplex.mul_error (q := 100) (by norm_num) (⟨3, 4⟩ : QComplex) ⟨5, 6⟩
  exact h.trans_eq (by norm_num)

/-- `QComplex.butterfly_error`: for `a = b = ⟨1000, 0⟩` (that is, `1`) and
`w = ⟨0, 1000⟩` (that is, `i`) over `q = 1000`, with exact `A = B = 1`, `W = i` and zero input
errors, both butterfly outputs are within `2 / 1000` of the exact values. -/
example :
    ‖QComplex.toComplex 1000 ((⟨1000, 0⟩ : QComplex).add
          ((⟨1000, 0⟩ : QComplex).mul 1000 ⟨0, 1000⟩)) -
        ((1 : ℂ) + (1 : ℂ) * Complex.I)‖ ≤ 2 / 1000 ∧
    ‖QComplex.toComplex 1000 ((⟨1000, 0⟩ : QComplex).sub
          ((⟨1000, 0⟩ : QComplex).mul 1000 ⟨0, 1000⟩)) -
        ((1 : ℂ) - (1 : ℂ) * Complex.I)‖ ≤ 2 / 1000 := by
  have ha' : QComplex.toComplex 1000 (⟨1000, 0⟩ : QComplex) = 1 := by
    apply Complex.ext <;> simp [QComplex.toComplex, decode]
  have hw' : QComplex.toComplex 1000 (⟨0, 1000⟩ : QComplex) = Complex.I := by
    apply Complex.ext <;> simp [QComplex.toComplex, decode]
  have ha : ‖QComplex.toComplex 1000 (⟨1000, 0⟩ : QComplex) - (1 : ℂ)‖ ≤ (0 : ℝ) := by
    rw [ha', sub_self, norm_zero]
  have hw : ‖QComplex.toComplex 1000 (⟨0, 1000⟩ : QComplex) - Complex.I‖ ≤ (0 : ℝ) := by
    rw [hw', sub_self, norm_zero]
  have h := QComplex.butterfly_error (q := 1000) (by norm_num) (a := ⟨1000, 0⟩)
    (b := ⟨1000, 0⟩) (w := ⟨0, 1000⟩) (A := 1) (B := 1) (W := Complex.I)
    (EA := 0) (EB := 0) (EW := 0) ha ha hw (by simp)
  simpa using h

/-- `alternating_horner_error`: with `n = 2`, `z = z' = 1 / 2`, coefficients `[1, 0]`, exact
values `[1, 0, 0]` and approximate values `[5 / 4, 1 / 4, 0]`, step error `3 / 8` and zero
coefficient and argument errors give `|5 / 4 - 1| = 1 / 4 ≤ 2 * 3 / 8 = 3 / 4`. -/
example : |hornerApprox 0 - hornerExact 0| ≤ (2 : ℝ) * (3 / 8 + 0 + 1 * 0) := by
  have h := alternating_horner_error (n := 2) (exact := hornerExact)
    (approximate := hornerApprox) (coeff := hornerCoeff) (coeff' := hornerCoeff)
    (z := 1 / 2) (z' := 1 / 2) (ec := 0) (er := 3 / 8) (ez := 0) (bound := 1)
    (by norm_num) (by norm_num) (by norm_num [hornerExact]) (by norm_num [hornerApprox])
    (by intro j hj; interval_cases j <;> norm_num [hornerCoeff, hornerExact])
    (by intro j hj; interval_cases j <;> norm_num [hornerCoeff, hornerApprox])
    (by intro j hj; interval_cases j <;> norm_num [hornerCoeff])
    (by intro j hj; interval_cases j <;> norm_num [hornerExact])
  simpa [hornerApprox, hornerExact] using h

/-- `q40_horner_rounding_budget`: `13 * (1 / 2^41 + 1 / 2^41 + 6 / 2^41) < 5e-11`. -/
example : (13 : ℝ) * (1 / 2 ^ 41 + 1 / 2 ^ 41 + 6 / 2 ^ 41) < 5e-11 :=
  q40_horner_rounding_budget

end GoldbachCircleToolkitExamples
