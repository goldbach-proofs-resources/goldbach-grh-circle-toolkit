/-
ZanyDReam with OpenAI Codex. Apache-2.0.
Example for polynomial matrix square roots.
-/
import GoldbachCircleToolkit.PolynomialMatrixRootKit

namespace GoldbachCircleToolkit.PolynomialMatrixRootDemo

open Polynomial PolynomialMatrixRoot

/-- The indeterminate has a square root modulo the chosen polynomial,
although it has no square root in the polynomial ring itself. -/
theorem residueRootDemo {K : Type*} [Field K] [NeZero (2 : K)]
    (q : K[X]) (hm : q.Monic) (hs : q.Splits)
    (hr : ∀ a ∈ q.roots, a ≠ 0 ∧ ∃ z : K, z ^ 2 = a) :
    (∃ p : K[X], q ∣ p ^ 2 - X) ∧ (∀ p : K[X], p ^ 2 ≠ X) := by
  refine ⟨sqrt_mod q hm hs hr, fun p => ?_⟩
  simpa using simple_zero (0 : K) p 1 (le_refl 2) (by simp)

/-- A single square root commutes with every matrix commuting with the input. -/
theorem commutingRootDemo {K ι : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (hA : IsUnit A) :
    ∃ B : Matrix ι ι K, B ^ 2 = A ∧ ∀ T, Commute T A → Commute T B := by
  obtain ⟨p,hp⟩ := exists_polynomial_sqrt A hA
  refine ⟨aeval A p,hp,fun T ht => ?_⟩
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact (Algebra.commutes a T).symm
  | add f g hf hg =>
    rw [map_add]
    exact hf.add_right hg
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    exact h.mul_right ht

end GoldbachCircleToolkit.PolynomialMatrixRootDemo
