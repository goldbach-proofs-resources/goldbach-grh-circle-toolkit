/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

calibrate solves a system of product equations for prescribed isolated activations.
For loop-free neighbourhoods, the product is the probability that a vertex is
active and none of its neighbours is active under independent sampling.
The proof uses the least fixed point of a monotone map on a product of intervals.
Original formalization by AstrumNya. Only the standard axioms are used.
-/
import Mathlib

namespace GoldbachCircleToolkit.IsolatedActivationKit

open Finset
variable {ι : Type*}

/-- Bounds for products of complements under a pointwise ordering. -/
theorem product_bounds (s : Finset ι) (a b : ι → ℝ)
    (h₁ : ∀ i, 0 ≤ a i) (h₂ : ∀ i, a i ≤ b i) (h₃ : ∀ i, b i ≤ 1) :
    1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 - b i) ∧
    ∏ i ∈ s, (1 - b i) ≤ ∏ i ∈ s, (1 - a i) ∧
    ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨l,m,r⟩ := ih
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    have hp : 0 ≤ ∏ j ∈ s, (1 - b j) := prod_nonneg fun j _ => sub_nonneg.mpr (h₃ j)
    have ha := h₁ i
    have hb := h₂ i
    have hc := h₃ i
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg (ha.trans hb) (sub_nonneg.mpr (m.trans r))]
    · exact mul_le_mul (by linarith) m hp (by linarith)
    · nlinarith [mul_nonneg ha (hp.trans m)]

/-- Prescribe the products exactly using a monotone map on a complete lattice. -/
theorem calibrate (N : ι → Finset ι) (x : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ x i) (h₁ : ∀ i, x i ≤ 1 / 2)
    (hN : ∀ i, ∑ j ∈ N i, x j ≤ 1 / 4) :
    ∃ t : ι → ℝ, (∀ i, x i ≤ t i ∧ t i ≤ 2 * x i) ∧
      ∀ i, t i * ∏ j ∈ N i, (1 - t j) = x i := by
  let T := ι → Set.Icc (0 : ℝ) 1
  let a (u : T) (i : ι) := (1 + (u i : ℝ)) * x i
  have ha (u : T) (i : ι) : x i ≤ a u i ∧ a u i ≤ 2 * x i := by
    dsimp [a]
    constructor
    · nlinarith [mul_nonneg (u i).property.1 (h₀ i)]
    · nlinarith [mul_le_mul_of_nonneg_right (u i).property.2 (h₀ i)]
  let D (u : T) (i : ι) := ∏ j ∈ N i, (1 - a u j)
  have hd (u : T) (i : ι) : 1 / 2 ≤ D u i ∧ D u i ≤ 1 := by
    obtain ⟨h,_,k⟩ := product_bounds (N i) (a u) (a u)
      (fun j => (h₀ j).trans (ha u j).1) (fun _ => le_rfl)
      (fun j => (ha u j).2.trans (by linarith [h₁ j]))
    have l : ∑ j ∈ N i, a u j ≤ 2 * ∑ j ∈ N i, x j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => (ha u j).2
    exact ⟨le_trans (by linarith [hN i]) h, k⟩
  have pos (u : T) (i : ι) : 0 < D u i := by linarith [(hd u i).1]
  let F : T →o T := {
    toFun := fun u i => ⟨1 / D u i - 1, by
      constructor
      · apply sub_nonneg.mpr
        exact (le_div_iff₀ (pos u i)).mpr (by linarith [(hd u i).2])
      · apply sub_le_iff_le_add.mpr
        exact (div_le_iff₀ (pos u i)).mpr (by linarith [(hd u i).1])⟩
    monotone' := by
      intro u v huv i
      apply Subtype.mk_le_mk.mpr
      refine sub_le_sub ?_ le_rfl
      exact one_div_le_one_div_of_le (pos v i) (product_bounds (N i) (a u) (a v)
        (fun j => (h₀ j).trans (ha u j).1)
        (fun j => mul_le_mul_of_nonneg_right
          (by linarith [show (u j : ℝ) ≤ (v j : ℝ) from huv j]) (h₀ j))
        (fun j => (ha v j).2.trans (by linarith [h₁ j]))).2.1 }
  let u := F.lfp
  refine ⟨a u, ha u, ?_⟩
  intro i
  have he : 1 / D u i - 1 = (u i : ℝ) :=
    congrArg (fun v : T => (v i : ℝ)) F.map_lfp
  change (1 + (u i : ℝ)) * x i * D u i = x i
  rw [← he]
  have hn := (pos u i).ne'
  field_simp
  ring

end GoldbachCircleToolkit.IsolatedActivationKit
