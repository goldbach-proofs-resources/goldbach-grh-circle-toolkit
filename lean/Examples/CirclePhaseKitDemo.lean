/-
Worked drop-in examples for `GoldbachCircleToolkit.CirclePhaseKit`: one concrete numerical
instance per public lemma, on the unit circle and on `ℂ` (`1/2`, `1/4`, `1`, `1/3`, `1/6`,
`3`, `-2`, `5`).  No `#eval`; every statement is a Lean theorem.
-/
import GoldbachCircleToolkit.CirclePhaseKit

open Complex

namespace GoldbachCircleToolkitExamples

namespace CirclePhaseDemo

open GoldbachCircleToolkit.CirclePhase

/-- Bridge at `x = 1/2`: `phase (1/2) = char (1/2)`, and both equal `-1`. -/
theorem phaseHalfDemo : GoldbachCircleToolkit.phase (1 / 2) = (char (1 / 2) : ℂ) :=
  phase_eq_char (1 / 2)

theorem phaseHalfValueDemo : (char (1 / 2) : ℂ) = -1 := by
  rw [coe_char]
  have h : (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- Bridge at `x = 1/2`: `NormalisedExp.e (1/2) = char (1/2) = -1`. -/
theorem eHalfDemo : GoldbachCircleToolkit.NormalisedExp.e (1 / 2) = (char (1 / 2) : ℂ) :=
  e_eq_char (1 / 2)

/-- Coercion rewrite at `x = 1`: `(char 1 : ℂ) = exp (2πi) = 1`. -/
theorem coeCharOneDemo : (char 1 : ℂ) = Complex.exp (↑(2 * Real.pi * 1) * Complex.I) :=
  coe_char 1

theorem coeCharOneValueDemo : (char (1 : ℝ) : ℂ) = 1 := by
  rw [coe_char]
  have h : (↑(2 * Real.pi * (1 : ℝ)) : ℂ) * Complex.I =
      (2 * (↑Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- `Circle` form at `x = 1/4`: `char (1/4) = Circle.exp (π/2)`. -/
theorem charCircleExpQuarterDemo :
    char (1 / 4) = Circle.exp (2 * Real.pi * (1 / 4)) :=
  char_apply_circle_exp (1 / 4)

/-- Unit at `0`: `char 0 = 1`. -/
theorem charZeroDemo : char 0 = 1 :=
  char_zero

/-- Group law at `x = y = 1/4`: `char (1/2) = char (1/4) * char (1/4)`. -/
theorem charAddQuarterDemo : char (1 / 2 : ℝ) = char (1 / 4) * char (1 / 4) := by
  have h : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
  rw [← h]
  exact char_add (1 / 4) (1 / 4)

/-- Inverse at `x = 1/4`: `char (-1/4) = (char (1/4))⁻¹`. -/
theorem charNegQuarterDemo : char (-(1 / 4) : ℝ) = (char (1 / 4))⁻¹ :=
  char_neg (1 / 4)

/-- Integral period at `n = 3` and `n = -2`. -/
theorem charIntThreeDemo : char (3 : ℝ) = 1 := by
  simpa using char_int (3 : ℤ)

theorem charIntNegTwoDemo : char (-2 : ℝ) = 1 := by
  simpa using char_int (-2 : ℤ)

/-- Natural period at `k = 5`. -/
theorem charNatFiveDemo : char (5 : ℝ) = 1 := by
  simpa using char_nat 5

/-- Unit circle at `x = 1/3`. -/
theorem normCharThirdDemo : ‖(char (1 / 3) : ℂ)‖ = 1 :=
  norm_char (1 / 3)

/-- Conjugation at `x = 1/6`. -/
theorem charConjSixthDemo :
    starRingEnd ℂ (char (1 / 6) : ℂ) = (char (-(1 / 6)) : ℂ) :=
  char_conj (1 / 6)

end CirclePhaseDemo

end GoldbachCircleToolkitExamples
