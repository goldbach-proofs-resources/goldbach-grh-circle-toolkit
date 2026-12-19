import GoldbachCircleToolkit.SquarefreeArithmeticDerivativeJacobiKit

/-! Concrete uses of the public reciprocity API, including the empty-set boundary. -/

namespace GoldbachCircleToolkit.Examples

open SquarefreeArithmeticDerivativeJacobi
open scoped BigOperators

theorem arithmeticDerivativeJacobiNegativeDemo :
    jacobiSym (sqfArithDeriv ({3, 7} : Finset ℕ) : ℤ)
      (∏ p ∈ ({3, 7} : Finset ℕ), p) = -1 := by
  have h := lagarias_derivative_jacobi ({3, 7} : Finset ℕ)
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num)
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num)
  norm_num at h ⊢
  exact h

theorem arithmeticDerivativeJacobiPositiveDemo :
    jacobiSym (sqfArithDeriv ({5, 13} : Finset ℕ) : ℤ)
      (∏ p ∈ ({5, 13} : Finset ℕ), p) = 1 := by
  apply lagarias_derivative_jacobi_one_mod_four
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num

theorem arithmeticDerivativeJacobiEmptyDemo :
    jacobiSym (sqfArithDeriv (∅ : Finset ℕ) : ℤ)
      (∏ p ∈ (∅ : Finset ℕ), p) = 1 := by
  exact lagarias_derivative_jacobi_one_mod_four ∅ (by simp) (by simp)

end GoldbachCircleToolkit.Examples
