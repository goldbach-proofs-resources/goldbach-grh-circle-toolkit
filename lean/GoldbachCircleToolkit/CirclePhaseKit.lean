/-
Notation bridge to Mathlib's canonical additive character (pure Mathlib).

The toolkit spells the additive character `x ↦ exp (2 * π * x * I)` in several places: the
`ℂ`-valued `GoldbachCircleToolkit.phase` of `FareySobolevKit`, the `ℂ`-valued
`GoldbachCircleToolkit.NormalisedExp.e` of `NormalisedExpKit`, and a private `eChar` of
`ContinuousParsevalTrigKit`.  Mathlib already owns the canonical object
`Real.fourierChar : AddChar ℝ Circle`, whose values lie on the unit circle.

This module is only the notation bridge: `char := Real.fourierChar` (definitionally equal, not a
new character), the two bridges `phase_eq_char` / `e_eq_char`, the coercion and `Circle.exp`
normal forms `coe_char` / `char_apply_circle_exp`, and the `Circle`-valued group law, unit-circle,
integer-period and conjugation facts.  No `ℂ`-valued phase algebra is re-proved here; downstream
code should prefer `Real.fourierChar` (written `𝐞` in the `FourierTransform` scope) directly.

Mathematical source: Mathlib's `Real.fourierChar` (`Mathlib/Analysis/Complex/Circle.lean`) and the
toolkit-local `phase` / `NormalisedExp.e`.  This is a local notation unification inside the
toolkit, not an adaptation of external code; no external axiom is used.  Full attribution lives in
`docs/attribution.d/CirclePhaseKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.NormalisedExpKit

namespace GoldbachCircleToolkit.CirclePhase

open Complex
open scoped ComplexConjugate

variable (x y : ℝ) (n : ℤ) (k : ℕ)

/-- 规范化加法特征 `x ↦ exp(2πix)`，即 Mathlib 的 `Real.fourierChar`（定义相等，非新记号）。 -/
noncomputable def char : AddChar ℝ Circle := Real.fourierChar

/-- 桥：现存 `ℂ` 值 `phase`（FareySobolevKit）等于 `char`。 -/
theorem phase_eq_char (x : ℝ) :
    GoldbachCircleToolkit.phase x = (char x : ℂ) := by
  rfl

/-- 桥：`NormalisedExp.e` 等于 `char`。 -/
theorem e_eq_char (x : ℝ) :
    GoldbachCircleToolkit.NormalisedExp.e x = (char x : ℂ) := by
  have h : (char x : ℂ) = Complex.exp (↑(2 * Real.pi * x) * Complex.I) :=
    Real.fourierChar_apply x
  rw [h]
  unfold GoldbachCircleToolkit.NormalisedExp.e
  congr 1
  push_cast
  ring

/-- 系数改写：`char x` 落到 `ℂ` 即 `exp(2πix)`。 -/
theorem coe_char (x : ℝ) :
    (char x : ℂ) = Complex.exp (↑(2 * Real.pi * x) * Complex.I) := by
  exact Real.fourierChar_apply x

/-- `Circle` 形：`char x = Circle.exp (2πx)`。 -/
theorem char_apply_circle_exp (x : ℝ) :
    char x = Circle.exp (2 * Real.pi * x) := by
  exact Real.fourierChar_apply' x

/-- `char` 是加法特征：`char 0 = 1`。 -/
theorem char_zero : char 0 = 1 := by
  exact AddChar.map_zero_eq_one char

/-- `char` 是加法特征：`char (x + y) = char x * char y`。 -/
theorem char_add (x y : ℝ) : char (x + y) = char x * char y := by
  exact AddChar.map_add_eq_mul char x y

/-- `char` 是加法特征：`char (-x) = (char x)⁻¹`。 -/
theorem char_neg (x : ℝ) : char (-x) = (char x)⁻¹ := by
  exact AddChar.map_neg_eq_inv char x

/-- 整周期：`char n = 1`（`n : ℤ`）。 -/
theorem char_int (n : ℤ) : char (n : ℝ) = 1 := by
  apply Subtype.ext
  rw [coe_char, Circle.coe_one]
  have h : (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- 整周期：`char k = 1`（`k : ℕ`）。 -/
theorem char_nat (k : ℕ) : char (k : ℝ) = 1 := by
  simpa using char_int (k : ℤ)

/-- `char` 取值在单位圆上。 -/
theorem norm_char (x : ℝ) : ‖(char x : ℂ)‖ = 1 := by
  exact Circle.norm_coe (char x)

/-- 共轭：`starRingEnd ℂ (char x) = char (-x)`。 -/
theorem char_conj (x : ℝ) :
    starRingEnd ℂ (char x : ℂ) = (char (-x) : ℂ) := by
  exact Circle.starRingEnd_addChar (e := char) x

end GoldbachCircleToolkit.CirclePhase
