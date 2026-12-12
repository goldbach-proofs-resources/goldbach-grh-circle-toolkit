import GoldbachCircleToolkit.CenteredCharacterSumKit

/-!
# End-to-end demo for `CenteredCharacterSumKit`

The two bounds of the kit, and the two facts about the mean that drive them.
-/

namespace GoldbachCircleToolkit.CenteredCharacterSumDemo

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators Topology
open GoldbachCircleToolkit.CenteredCharacterSum

variable {q : ℕ} [NeZero q]

/-- The mean of the principal character is `φ (q) / q`. -/
theorem centeredCharacterSumDemo_principal_mean :
    charMean (1 : DirichletCharacter ℂ q) = (q.totient : ℂ) / (q : ℂ) := by
  rw [charMean_eq]
  simp

/-- The mean of any other character is `0`. -/
theorem centeredCharacterSumDemo_mean_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    charMean χ = 0 := by
  rw [charMean_eq]
  simp [hχ]

/-- Either way its norm is at most `1`. -/
theorem centeredCharacterSumDemo_mean_norm (χ : DirichletCharacter ℂ q) : ‖charMean χ‖ ≤ 1 :=
  norm_charMean_le_one χ

/-- … so for a non-principal character the centered sum is the plain sum. -/
theorem centeredCharacterSumDemo_nonprincipal {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (n : ℕ) : integerRemainder χ n = charPartialSum χ n := by
  rw [integerRemainder, centeredCharacterSumDemo_mean_zero hχ, mul_zero, sub_zero]

/-- The centered sum is periodic … -/
theorem centeredCharacterSumDemo_periodic (χ : DirichletCharacter ℂ q) :
    Function.Periodic (integerRemainder χ) q :=
  integerRemainder_periodic χ

/-- … and of norm at most `2 q` at an integer endpoint. -/
theorem centeredCharacterSumDemo_int_bound (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖integerRemainder χ n‖ ≤ 2 * (q : ℝ) :=
  norm_integerRemainder_le χ n

/-- At a real endpoint it is at most `3 q` … -/
theorem centeredCharacterSumDemo_real_bound (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖periodicRemainder χ x‖ ≤ 3 * (q : ℝ) :=
  norm_periodicRemainder_le χ x

/-- … and it is `0` at and below `1`. -/
theorem centeredCharacterSumDemo_zero (χ : DirichletCharacter ℂ q) : periodicRemainder χ 1 = 0 := by
  simp [periodicRemainder]

/-- One block of length `q` carries the full character sum, wherever it starts. -/
theorem centeredCharacterSumDemo_block (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q)) = ∑ a : ZMod q, χ a :=
  sum_character_block χ m

end GoldbachCircleToolkit.CenteredCharacterSumDemo
