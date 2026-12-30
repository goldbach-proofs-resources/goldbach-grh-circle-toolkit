/-
Recover signed rank counts from a rational polynomial identity on natural numbers.
Main results include GradedCounting.interp.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Order

namespace GoldbachCircleToolkit

namespace GradedCounting
open Polynomial Finset in
theorem interp {n : ℕ} (a : ℕ → ℚ) (c : Fin n → ℕ)
    (he : ∀ q : ℕ, (∑ i ∈ Finset.range (n+1), a i * (q:ℚ)^i) =
      ∑ r : Fin n, (-1:ℚ)^r.val * (c r : ℚ) * (q:ℚ)^(n-r.val)) (r : Fin n) :
    (-1 : ℚ)^r.val * a (n-r.val) = (c r : ℚ) := by
  have hp : (∑ i ∈ Finset.range (n+1), C (a i) * X^i) =
      ∑ s : Fin n, C ((-1:ℚ)^s.val * (c s : ℚ)) * X^(n-s.val) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨q, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact he q
  have ht := congrArg (fun P : ℚ[X] => P.coeff (n-r.val)) hp
  have hi : n-r.val ∈ Finset.range (n+1) := mem_range.mpr (by omega)
  have heq (s : Fin n) : n-r.val = n-s.val ↔ r = s := by omega
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, heq, sum_ite_eq, hi, mem_univ,
    ite_true] at ht
  rw [ht, ← mul_assoc, ← mul_pow]
  simp

end GradedCounting

end GoldbachCircleToolkit
