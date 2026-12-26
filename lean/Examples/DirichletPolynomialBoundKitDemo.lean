/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.DirichletPolynomialBoundKit`: concrete instances of
the sign of `ζ` to the left of `1`, of the pole-removed zeta bound on the disc about `2`,
and of the uniform quadratic bound for the regularized `L`-function.
-/
import GoldbachCircleToolkit.DirichletPolynomialBoundKit

namespace GoldbachCircleToolkit.DirichletPolynomialBoundDemo

open scoped Classical in
/-- Three concrete instances: `ζ` has negative real part at `99/100` and at `4/5`; the
regularized `L`-function of the trivial character mod `8` at `s = 2` is at most `25 · 8 · 9`;
and `‖ζ(3/2) - (1/2)⁻¹‖ ≤ 17`. -/
theorem dirichletPolynomialBoundDemo :
    (riemannZeta (99/100 : ℝ)).re < 0 ∧
    (riemannZeta (4/5 : ℝ)).re < 0 ∧
    ‖(if (1 : DirichletCharacter ℂ 8) = 1 then DirichletCharacter.LFunctionTrivChar₁ 8 (2 : ℂ)
      else (1 : DirichletCharacter ℂ 8).LFunction (2 : ℂ))‖ ≤ 25 * 8 * 9 ∧
    ‖riemannZeta ((3/2 : ℝ) : ℂ) - (((3/2 : ℝ) : ℂ) - 1)⁻¹‖ ≤ 17 := by
  refine ⟨GoldbachCircleToolkit.DirichletPolynomialBound.zeta_re_neg_near_one le_rfl (by norm_num),
    GoldbachCircleToolkit.DirichletPolynomialBound.riemannZeta_re_neg_of_two_third_le
      (by norm_num) (by norm_num), ?_, ?_⟩
  · have h := GoldbachCircleToolkit.DirichletPolynomialBound.norm_regularizedLFunction_le
      (1 : DirichletCharacter ℂ 8) (s := (2 : ℂ)) (by norm_num)
    convert h using 1
    norm_num
  · refine GoldbachCircleToolkit.DirichletPolynomialBound.riemannZeta_sub_pole_norm_le_seventeen
      ?_ (by norm_num)
    rw [Metric.mem_closedBall, dist_eq_norm]
    norm_num

end GoldbachCircleToolkit.DirichletPolynomialBoundDemo
