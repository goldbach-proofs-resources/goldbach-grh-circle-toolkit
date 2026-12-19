import GoldbachCircleToolkit.DirichletCharacterArithmeticKit

/-!
# End-to-end demo for `DirichletCharacterArithmeticKit`

The interface is exercised at concrete prime powers, at a concrete level, and on the zeta
function; the statements about quadratic characters are instantiated for any such character.
-/

namespace GoldbachCircleToolkit.DirichletCharacterArithmeticDemo

open ArithmeticFunction DirichletCharacter DirichletCharacterArithmetic Finset

/-- `ζ` is `1` at `2 ^ 3`. -/
theorem dirichletCharacterArithmeticDemo_zeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (2 ^ 3) = 1 :=
  primePower_zeta Nat.prime_two 3

/-- The constant function `1` is `0` there. -/
theorem dirichletCharacterArithmeticDemo_one : (1 : ArithmeticFunction ℂ) (2 ^ 3) = 0 := by
  rw [primePower_one Nat.prime_two 3]
  norm_num

/-- A quadratic character takes real values. -/
theorem dirichletCharacterArithmeticDemo_quadratic {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) (a : ZMod q) : (χ a).im = 0 :=
  quadratic_character_im hχ a

/-- Raising the level from `3` to `12` does not change the value at `5`. -/
theorem dirichletCharacterArithmeticDemo_changeLevel (χ : DirichletCharacter ℂ 3) :
    χ.changeLevel (show 3 ∣ 12 by norm_num) (5 : ZMod 12) = χ (5 : ZMod 3) :=
  changeLevel_natCast χ (show 3 ∣ 12 by norm_num) (by norm_num)

/-- A character is principal exactly when its primitive character is. -/
theorem dirichletCharacterArithmeticDemo_primitive (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 :=
  primitiveCharacter_eq_one_iff hq χ

/-- The `LSeries` of `ζ` at `2` is `ζ (2)`. -/
theorem dirichletCharacterArithmeticDemo_zeta_series :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) 2 = riemannZeta 2 :=
  LSeries_zeta_complex_eq (by norm_num)

/-- The mean of a non-principal character over a period is `0` … -/
theorem dirichletCharacterArithmeticDemo_mean_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : characterMean χ = 0 :=
  characterMean_eq_zero hχ

/-- … and of any character it has norm at most `1`. -/
theorem dirichletCharacterArithmeticDemo_mean_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖ ≤ 1 :=
  characterMean_norm_le χ

end GoldbachCircleToolkit.DirichletCharacterArithmeticDemo
