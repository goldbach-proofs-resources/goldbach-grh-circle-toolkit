import GoldbachCircleToolkit.SeparatedPolynomialFiberKit

/-!
# A sharp quadratic example

The two equations are `x² = 1` and `y² = 1` over the rationals. The upper
bound from the theorem is attained by choosing the signs independently.
-/

namespace GoldbachCircleToolkit.SeparatedPolynomialFiberDemo

open Polynomial SeparatedPolynomialFiber

noncomputable section

def squares (i j : Fin 2) : ℚ[X] := if i = j then X ^ 2 else 0

theorem regular_signs (p : Fin 2 → ℚ) (hp : ∀ j, p j ^ 2 = 1) :
    p ∈ regularFiber squares (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> simp [systemValue, squares, hp]
  have matrix : jacobian squares p = Matrix.diagonal (fun i => 2 * p i) := by
    ext i j
    by_cases eq : i = j
    · subst j
      simp [jacobian, squares, derivative_pow]
    simp [jacobian, squares, eq]
  rw [matrix, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have nz : p i ≠ 0 := fun e => by simpa [e] using hp i
  exact mul_ne_zero (by norm_num) nz

theorem separatedPolynomialFiberKitDemo :
    (regularFiber squares (fun _ => 1)).encard = 4 := by
  have degree (i j : Fin 2) : (squares i j).natDegree ≤ 2 := by
    by_cases h : i = j <;> simp [squares, h]
  apply le_antisymm
  · simpa using regularFiber_encard_le (by decide : 0 < 2) degree (fun _ => 1)
  let signs (p : Fin 2 → Bool) (i : Fin 2) : ℚ := if p i then 1 else -1
  have ok (p) : signs p ∈ regularFiber squares (fun _ => 1) := by
    apply regular_signs
    intro j
    unfold signs
    split <;> norm_num
  have inj : Function.Injective signs := by
    intro p q h
    funext i
    have e := congrFun h i
    cases a : p i <;> cases b : q i <;> first | rfl | norm_num [signs, a, b] at e
  have le := ENat.card_le_card_of_injective
    (f := fun p => (⟨signs p, ok p⟩ : ↥(regularFiber squares (fun _ => 1))))
    (fun _ _ h => inj (Subtype.ext_iff.mp h))
  simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fun] using le

end

end GoldbachCircleToolkit.SeparatedPolynomialFiberDemo
