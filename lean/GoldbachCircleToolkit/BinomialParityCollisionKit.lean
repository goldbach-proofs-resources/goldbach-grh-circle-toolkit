/-
Copyright (c) 2026 YZ-YZ-1995. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Binomial parity and collision probabilities

The binomial generating sum gives closed forms for the even and odd masses.
Grouping outcomes by parity bounds the probability that two independent
binomial counts agree. The bound multiplies across coordinates with different
trial counts and success probabilities.
-/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset
open scoped BigOperators

open scoped Classical

namespace GoldbachCircleToolkit.BinomialParityCollision

/-- Binomial probability of `k` successes in `t` trials with success probability `u`. -/
def mass (t : ℕ) (u : ℝ) (k : ℕ) : ℝ := t.choose k * u^k * (1-u)^(t-k)

theorem generating_sum (t : ℕ) (u z : ℝ) :
    (∑ k ∈ range (t+1), mass t u k * z^k) = (1-u+u*z)^t := by
  rw [add_comm (1-u), add_pow]
  exact sum_congr rfl fun k _ => by rw [mul_pow]; unfold mass; ring

/-- The even and odd masses, including `u = 0`, `u = 1`, and zero trials. -/
theorem parity_masses (t : ℕ) (u : ℝ) :
    (∑ k ∈ (range (t+1)).filter Even, mass t u k) = (1+(1-2*u)^t)/2 ∧
    (∑ k ∈ (range (t+1)).filter (fun k => ¬Even k), mass t u k) = (1-(1-2*u)^t)/2 := by
  classical
  let S := range (t+1)
  let E := S.filter Even
  let O := S.filter (fun k => ¬ Even k)
  have htotal : (∑ k ∈ E, mass t u k) + ∑ k ∈ O, mass t u k = 1 := by
    rw [sum_filter_add_sum_filter_not]
    simpa only [S, one_pow, mul_one, sub_add_cancel] using generating_sum t u 1
  have hdiff : (∑ k ∈ E, mass t u k) - ∑ k ∈ O, mass t u k = (1-2*u)^t := by
    have he : (∑ k ∈ E, mass t u k * (-1 : ℝ)^k) = ∑ k ∈ E, mass t u k := by
      apply sum_congr rfl
      intro k hk
      rw [(show Even k from (mem_filter.mp hk).2).neg_one_pow, mul_one]
    have ho : (∑ k ∈ O, mass t u k * (-1 : ℝ)^k) = -(∑ k ∈ O, mass t u k) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      have h := (show ¬Even k from (mem_filter.mp hk).2)
      simp [neg_one_pow_eq_ite, h]
    have hg := generating_sum t u (-1)
    rw [← sum_filter_add_sum_filter_not S Even (fun k => mass t u k * (-1 : ℝ)^k), he, ho] at hg
    rw [show 1-u+u*(-1) = 1-2*u by ring] at hg
    exact hg
  constructor <;> linarith only [htotal, hdiff]

theorem collision_le (t : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∑ k ∈ range (t+1), (mass t u k)^2) ≤ (1+(1-2*u)^(2*t))/2 := by
  classical
  have hm (k : ℕ) : 0 ≤ mass t u k := by unfold mass; positivity
  obtain ⟨he,ho⟩ := parity_masses t u
  rw [← sum_filter_add_sum_filter_not (range (t+1)) Even (fun k => (mass t u k)^2)]
  calc
    _ ≤ (∑ k ∈ (range (t+1)).filter Even, mass t u k)^2 +
          (∑ k ∈ (range (t+1)).filter (fun k => ¬Even k), mass t u k)^2 :=
      add_le_add (sum_sq_le_sq_sum_of_nonneg (fun k _ => hm k))
        (sum_sq_le_sq_sum_of_nonneg (fun k _ => hm k))
    _ = _ := by rw [he,ho,Nat.mul_comm 2 t,pow_mul]; ring

/-- All coordinates may have different trial counts and success parameters. -/
theorem product_collision_le {ι : Type*} [Fintype ι] (t : ι → ℕ) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ v : ∀ i, Fin (t i + 1), (∏ i, mass (t i) (u i) (v i))^2) ≤
      ∏ i, (1+(1-2*u i)^(2*t i))/2 := by
  classical
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : ι) (v : Fin (t i+1)) => (mass (t i) (u i) v)^2)]
  apply prod_le_prod₀
  · intro i _
    exact sum_nonneg (fun k _ => sq_nonneg _)
  · intro i _
    rw [Fin.sum_univ_eq_sum_range (fun k => (mass (t i) (u i) k)^2)]
    exact collision_le (t i) (u i) (hu i).1 (hu i).2

end GoldbachCircleToolkit.BinomialParityCollision
