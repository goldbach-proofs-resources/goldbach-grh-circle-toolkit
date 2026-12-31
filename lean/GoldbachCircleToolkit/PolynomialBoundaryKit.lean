/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Two coefficients at prescribed degree bounds for products of polynomials.
The bounds need not be sharp, even after multiplication.
-/

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators

namespace GoldbachCircleToolkit.PolynomialBoundary

open Polynomial

variable {R ι : Type*} [CommSemiring R]

/-- Reflection at the sum of individual degree bounds factors through
the product, including over rings with zero divisors. -/
theorem reflect_prod (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    reflect (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, reflect (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (f j).natDegree ≤ d j := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hb : (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, d j :=
      (natDegree_prod_le _ _).trans (Finset.sum_le_sum hs)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      reflect_mul _ _ (h i (Finset.mem_insert_self _ _)) hb, ih hs]

private theorem eval_reflect (p : R[X]) (d : ℕ) : (reflect d p).eval 0 = p.coeff d := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]

/-- The coefficient at the sum of possibly unequal upper bounds. -/
theorem coeff_prod_at_bound (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  rw [← eval_reflect, reflect_prod s f d h, eval_prod]
  simp only [eval_reflect]

/-- Multiplicities can be included without requiring any leading coefficient to be a unit. -/
theorem coeff_prod_powers_at_bound (s : Finset ι) (f : ι → R[X]) (d e : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i ^ e i).coeff (∑ i ∈ s, e i * d i) =
      ∏ i ∈ s, ((f i).coeff (d i)) ^ e i := by
  rw [coeff_prod_at_bound s (fun i => f i ^ e i) (fun i => e i * d i)
    (fun i hi => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (h i hi)))]
  exact Finset.prod_congr rfl fun i hi => coeff_pow_of_natDegree_le (h i hi)

private theorem eval_derivative_reflect (p : R[X]) (d : ℕ) (h : p.natDegree ≤ d) :
    (derivative (reflect d p)).eval 0 = if d = 0 then 0 else p.coeff (d - 1) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect]
  cases d with
  | zero =>
    rw [revAt_eq_self_of_lt (by decide), coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  | succ d => simp [revAt_le (Nat.succ_pos d)]

/-- One degree below the bound, exactly one positive-bound factor contributes
its penultimate coefficient. A zero bound contributes no such term. -/
theorem coeff_prod_below_bound [DecidableEq ι] (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) (hd : 0 < ∑ i ∈ s, d i) :
    (∏ i ∈ s, f i).coeff ((∑ i ∈ s, d i) - 1) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, (f j).coeff (d j)) *
        (if d i = 0 then 0 else (f i).coeff (d i - 1)) := by
  have hb : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum h)
  have h1 := eval_derivative_reflect _ _ hb
  simp only [hd.ne', ite_false] at h1
  rw [reflect_prod s f d h, derivative_prod_finset, eval_finsetSum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_prod, eval_derivative_reflect _ _ (h i hi)]
  simp only [eval_reflect]

end GoldbachCircleToolkit.PolynomialBoundary
