/-
Copyright (c) 2026 The Goldbach Circle Toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Worked example for `GoldbachCircleToolkit.TwistedRegularizedLKit`. The only character modulo
`1` is principal, so its regularized L-function is `s ↦ (s - 1) ζ(s)`; at `s = 2` it is
`ζ(2) = π²/6`. The example evaluates it there and reads the kit's anchor bound, order
criterion, zero-freeness and rectangle finiteness at that point.
-/
import GoldbachCircleToolkit.TwistedRegularizedLKit

open Complex DirichletCharacter Set GoldbachCircleToolkit.TwistedRegularizedL
open scoped Real

namespace GoldbachCircleToolkit.TwistedRegularizedLDemo

/-- The regularized L-function of the character modulo `1` at `s = 2` is `π²/6`; the anchor
bound of the kit holds there; the analytic order is `0`; the principal flag is `1`; the
function is nonzero on the closed right half-plane; and its zeros on a compact rectangle form
a finite set. -/
theorem twistedRegularizedLDemo_mod_one :
    regularizedL (1 : DirichletCharacter ℂ 1) 2 = π ^ 2 / 6 ∧
      (1 / 4 : ℝ) ≤ ‖regularizedL (1 : DirichletCharacter ℂ 1) 2‖ ∧
      analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) 2 = 0 ∧
      principalFlag (1 : DirichletCharacter ℂ 1) = 1 ∧
      (∀ s : ℂ, 1 ≤ s.re → regularizedL (1 : DirichletCharacter ℂ 1) s ≠ 0) ∧
      {z : ℂ | z ∈ Icc 0 3 ×ℂ Icc (-1) 1 ∧ regularizedL (1 : DirichletCharacter ℂ 1) z = 0}.Finite := by
  have hval : regularizedL (1 : DirichletCharacter ℂ 1) 2 = π ^ 2 / 6 := by
    have h2 : (2 : ℂ) ≠ 1 := by norm_num
    have h1 : regularizedL (1 : DirichletCharacter ℂ 1) 2 = LFunctionTrivChar₁ 1 2 := by
      simp only [regularizedL, eq_self, ite_true]
    have hz : LFunctionTrivChar 1 2 = riemannZeta 2 :=
      congrFun (LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))) 2
    rw [h1, LFunctionTrivChar₁, Function.update_of_ne h2]
    show ((2 : ℂ) - 1) * LFunctionTrivChar 1 2 = π ^ 2 / 6
    rw [hz, show ((2 : ℂ) - 1) = 1 by norm_num, one_mul, riemannZeta_two]
  have hne : regularizedL (1 : DirichletCharacter ℂ 1) 2 ≠ 0 :=
    regularizedL_ne_zero_ge_one _ (by norm_num)
  refine ⟨hval, ?_, ?_, ?_, fun s hs => regularizedL_ne_zero_ge_one _ hs,
    finite_box_zeros _ _ _ _ _⟩
  · have hanchor := norm_regularizedL_anchor (1 : DirichletCharacter ℂ 1) 0
    have h20 : (⟨2, 0⟩ : ℂ) = (2 : ℂ) := by
      rfl
    rw [h20] at hanchor
    exact hanchor
  · exact Nat.eq_zero_of_not_pos fun h =>
      hne ((regularizedL_analyticOrderNatAt_pos_iff (1 : DirichletCharacter ℂ 1) 2).mp h)
  · simp [principalFlag]

end GoldbachCircleToolkit.TwistedRegularizedLDemo
