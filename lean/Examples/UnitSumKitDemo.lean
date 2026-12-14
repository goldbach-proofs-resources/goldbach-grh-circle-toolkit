/-
Worked examples for `GoldbachCircleToolkit.UnitSumKit`.

Each public theorem of the kit is instantiated at a concrete modulus or a concrete matrix:
`zmod_unit_sum_three_demo` and `zmod15_unit_sum_two_demo` for `zmod_unit_sum_odd`,
`matrix2x2_field_demo` and `matrix3x3_field_demo` for `matrix_unit_sum_field`.  The `example`s
spell out the explicit witnesses — `4 + (-1) = 3` in `ZMod 9`, `1 + 1 = 2` in `ZMod 15`,
`!![1,1;1,0] + !![0,-1;-1,0] = !![1,0;0,0]` and
`!![1,1,0;1,0,0;0,0,1] + !![0,-1,0;-1,1,0;0,0,-1] = !![1,0,0;0,1,0;0,0,0]` over `ℚ` — so each
decomposition is also checked numerically with `norm_num` against `Matrix.det_fin_two` /
`Matrix.det_fin_three`.
-/
import GoldbachCircleToolkit.UnitSumKit

namespace GoldbachCircleToolkit.UnitSumKitDemo

open GoldbachCircleToolkit.UnitSumKit
open Matrix

/-! ## `ZMod n` for odd `n` -/

/-- `3 = 4 + (-1)` in `ZMod 9`: `4` is coprime to `9` and `-1` is a unit. -/
theorem zmod9_unit_sum_three_demo :
    ∃ a b : ZMod 9, IsUnit a ∧ IsUnit b ∧ a + b = (3 : ZMod 9) :=
  zmod_unit_sum_odd 9 (by norm_num) 3

/-- The witness used in `zmod9_unit_sum_three_demo`, checked directly. -/
example : IsUnit (4 : ZMod 9) ∧ IsUnit (-1 : ZMod 9) ∧ (4 : ZMod 9) + (-1) = 3 :=
  ⟨(ZMod.isUnit_iff_coprime 4 9).mpr (by norm_num), isUnit_one.neg, by norm_num⟩

/-- `2 = 1 + 1` in `ZMod 15`: the unit case of the prime-power argument, halving `2` by its
inverse modulo `15` (which gives `u = 1`). -/
theorem zmod15_unit_sum_two_demo :
    ∃ a b : ZMod 15, IsUnit a ∧ IsUnit b ∧ a + b = (2 : ZMod 15) :=
  zmod_unit_sum_odd 15 (by norm_num) 2

/-- The witness used in `zmod15_unit_sum_two_demo`, checked directly. -/
example : IsUnit (1 : ZMod 15) ∧ IsUnit (1 : ZMod 15) ∧ (1 : ZMod 15) + 1 = 2 :=
  ⟨isUnit_one, isUnit_one, by norm_num⟩

/-! ## Matrices over a field -/

/-- The singular matrix `!![1, 0; 0, 0]` over `ℚ` is a sum of two matrices of unit
determinant. -/
theorem matrix2x2_field_demo :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ, IsUnit X.det ∧ IsUnit Y.det ∧
      !![(1 : ℚ), 0; 0, 0] = X + Y :=
  matrix_unit_sum_field ℚ 2 (by norm_num) !![(1 : ℚ), 0; 0, 0]

/-- The explicit witness used in `matrix2x2_field_demo`: `!![1,1;1,0] + !![0,-1;-1,0]` over
`ℚ`, both determinants being `-1`. -/
example : IsUnit (!![(1 : ℚ), 1; 1, 0]).det ∧ IsUnit (!![(0 : ℚ), -1; -1, 0]).det ∧
    !![(1 : ℚ), 0; 0, 0] = !![(1 : ℚ), 1; 1, 0] + !![(0 : ℚ), -1; -1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (!![(1 : ℚ), 1; 1, 0]).det = -1 by norm_num [Matrix.det_fin_two]]
    exact isUnit_one.neg
  · rw [show (!![(0 : ℚ), -1; -1, 0]).det = -1 by norm_num [Matrix.det_fin_two]]
    exact isUnit_one.neg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num

/-- The singular matrix `!![1, 0, 0; 0, 1, 0; 0, 0, 0]` over `ℚ` is a sum of two matrices of
unit determinant. -/
theorem matrix3x3_field_demo :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℚ, IsUnit X.det ∧ IsUnit Y.det ∧
      !![(1 : ℚ), 0, 0; 0, 1, 0; 0, 0, 0] = X + Y :=
  matrix_unit_sum_field ℚ 3 (by norm_num) !![(1 : ℚ), 0, 0; 0, 1, 0; 0, 0, 0]

/-- The explicit witness used in `matrix3x3_field_demo`, namely the `(1, 1, 0)` case of the
`3 × 3` basis of the decomposition, with determinants `-1` and `1`. -/
example : IsUnit (!![(1 : ℚ), 1, 0; 1, 0, 0; 0, 0, 1]).det ∧
    IsUnit (!![(0 : ℚ), -1, 0; -1, 1, 0; 0, 0, -1]).det ∧
    !![(1 : ℚ), 0, 0; 0, 1, 0; 0, 0, 0] =
      !![(1 : ℚ), 1, 0; 1, 0, 0; 0, 0, 1] + !![(0 : ℚ), -1, 0; -1, 1, 0; 0, 0, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (!![(1 : ℚ), 1, 0; 1, 0, 0; 0, 0, 1]).det = -1 by
        norm_num [Matrix.det_fin_three]]
    exact isUnit_one.neg
  · rw [show (!![(0 : ℚ), -1, 0; -1, 1, 0; 0, 0, -1]).det = 1 by
        norm_num [Matrix.det_fin_three]]
    exact isUnit_one
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end GoldbachCircleToolkit.UnitSumKitDemo
