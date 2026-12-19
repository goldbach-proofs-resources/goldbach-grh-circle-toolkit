import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Directed deletion in weighted complex Gram sums

Each row may discard its own ordered pairs of distinct labels. We preserve the
sign of every retained real inner product and charge the smaller of two bounds
for discarded pairs. All statements allow zero weights and empty sums.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

namespace GoldbachCircleToolkit.DirectedGramDeletion

open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι α : Type*} (P : Finset α) (x : α → ℂ) (D : Finset (α × α))

/-- Squared norm of the vector of label values. -/
def energy : ℝ := ∑ p ∈ P, ‖x p‖ ^ 2

/-- Total energy at a chosen endpoint, counting one occurrence per edge. -/
def endpointEnergy (f : α × α → α) : ℝ := ∑ a ∈ D, ‖x (f a)‖ ^ 2

/-- Take the better of the edge count and endpoint energy estimates. -/
def cost : ℝ :=
  min (Real.sqrt D.card * energy P x)
    (Real.sqrt (endpointEnergy x D Prod.fst * endpointEnergy x D Prod.snd))

/-- Signed correlation over the remaining ordered pairs. -/
def retained [DecidableEq α] : ℝ :=
  ∑ a ∈ P.offDiag \ D, (x a.1 * conj (x a.2)).re

theorem energy_nonneg : 0 ≤ energy P x :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem product_sum_le (hD : D ⊆ P.offDiag) :
    (∑ a ∈ D, ‖x a.1‖ * ‖x a.2‖) ≤ Real.sqrt D.card * energy P x := by
  have hs : D ⊆ P ×ˢ P := by
    intro a ha
    obtain ⟨hp, hq, _⟩ := mem_offDiag.mp (hD ha)
    exact mem_product.mpr ⟨hp, hq⟩
  have hm : ∑ a ∈ D, (‖x a.1‖ * ‖x a.2‖) ^ 2 ≤ energy P x ^ 2 := by
    calc
      _ ≤ ∑ a ∈ P ×ˢ P, (‖x a.1‖ * ‖x a.2‖) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        rw [sum_product, energy, sq (∑ p ∈ P, ‖x p‖ ^ 2), sum_mul]
        simp only [mul_pow, mul_sum]
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun a => ‖x a.1‖ * ‖x a.2‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (energy_nonneg P x))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))

/-- The absolute correlation sum also fits the deletion budget. -/
theorem deleted_le_cost (hD : D ⊆ P.offDiag) :
    (∑ a ∈ D, ‖x a.1 * conj (x a.2)‖) ≤ cost P x D := by
  simp only [norm_mul, Complex.norm_conj]
  exact le_min (product_sum_le P x D hD) (Real.le_sqrt_of_sq_le
    (sum_mul_sq_le_sq_mul_sq D (fun a => ‖x a.1‖) (fun a => ‖x a.2‖)))

variable [DecidableEq α]

/-- Collect equal endpoints to express their energy as a degree-weighted sum. -/
theorem endpointEnergy_eq (f : α × α → α) (hf : ∀ a ∈ D, f a ∈ P) :
    endpointEnergy x D f =
      ∑ p ∈ P, ((D.filter (fun a => f a = p)).card : ℝ) * ‖x p‖ ^ 2 := by
  simpa only [endpointEnergy, sum_const, nsmul_eq_mul] using
    (sum_fiberwise_of_maps_to' hf (fun p => ‖x p‖ ^ 2)).symm

/-- In particular, a directed matching costs at most one copy of the energy. -/
theorem cost_le_degree {d : ℕ} (hD : D ⊆ P.offDiag)
    (hout : ∀ p ∈ P, (D.filter (fun a => a.1 = p)).card ≤ d)
    (hin : ∀ p ∈ P, (D.filter (fun a => a.2 = p)).card ≤ d) :
    cost P x D ≤ (d : ℝ) * energy P x := by
  have bound (f : α × α → α) (hf : ∀ a ∈ D, f a ∈ P)
      (hd : ∀ p ∈ P, (D.filter (fun a => f a = p)).card ≤ d) :
      endpointEnergy x D f ≤ (d : ℝ) * energy P x := by
    rw [endpointEnergy_eq P x D f hf, energy, mul_sum]
    exact sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd p hp)) (sq_nonneg _)
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (energy_nonneg P x)
  refine (min_le_right _ _).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨h, ?_⟩
  rw [sq]
  exact mul_le_mul (bound Prod.fst (fun _ ha => (mem_offDiag.mp (hD ha)).1) hout)
    (bound Prod.snd (fun _ ha => (mem_offDiag.mp (hD ha)).2.1) hin)
    (sum_nonneg fun _ _ => sq_nonneg _) h

/-- Bound the squared modulus of one row sum, keeping the retained signs. -/
theorem row_sq_le (hD : D ⊆ P.offDiag) :
    ‖∑ p ∈ P, x p‖ ^ 2 ≤ retained P x D + energy P x + cost P x D := by
  have single (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hg := sum_union (disjoint_diag_offDiag P)
    (f := fun a => (x a.1 * conj (x a.2)).re)
  rw [diag_union_offDiag, sum_product, sum_diag, ← sum_sdiff hD] at hg
  have he : ‖∑ p ∈ P, x p‖ ^ 2 = energy P x +
      (retained P x D + ∑ a ∈ D, (x a.1 * conj (x a.2)).re) := by
    simp only [energy, retained, single, map_sum, sum_mul, mul_sum, Complex.re_sum]
    rw [sum_comm]
    exact hg
  rw [he, ← add_assoc, add_comm (energy P x)]
  exact add_le_add le_rfl ((sum_le_sum fun _ _ => Complex.re_le_norm _).trans
    (deleted_le_cost P x D hD))

/-- Weighted pairing with a common input. Each row chooses its own directed
deletions and its own cheaper bound. No positivity of the input energy is needed. -/
theorem pairing_sq_le (S : Finset ι) (P : Finset α) (w : ι → ℝ) (u : ι → ℂ)
    (v : ι → α → ℂ) (D : ι → Finset (α × α))
    (hw : ∀ r ∈ S, 0 ≤ w r) (hD : ∀ r ∈ S, D r ⊆ P.offDiag) :
    ‖∑ r ∈ S, (w r : ℂ) * conj (u r) * ∑ p ∈ P, v r p‖ ^ 2 ≤
      (∑ r ∈ S, w r * ‖u r‖ ^ 2) * ∑ r ∈ S, w r *
        (retained P (v r) (D r) + energy P (v r) + cost P (v r) (D r)) := by
  calc
    _ ≤ (∑ r ∈ S, ‖(w r : ℂ) * conj (u r) * ∑ p ∈ P, v r p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ r ∈ S, w r * ‖u r‖ ^ 2) * ∑ r ∈ S, w r * ‖∑ p ∈ P, v r p‖ ^ 2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun r hr => mul_nonneg (hw r hr) (sq_nonneg _))
        (fun r hr => mul_nonneg (hw r hr) (sq_nonneg _)) ?_
      intro r hr
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw r hr)]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_)
        (sum_nonneg fun r hr => mul_nonneg (hw r hr) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (row_sq_le P (v r) (D r) (hD r hr)) (hw r hr)

end

end GoldbachCircleToolkit.DirectedGramDeletion
