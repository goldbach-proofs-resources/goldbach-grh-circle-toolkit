import GoldbachCircleToolkit.DirectedGramDeletionKit
import Mathlib.Tactic.Linarith

/-! A forcing criterion for positive surviving correlation. -/

namespace GoldbachCircleToolkit.DirectedGramDeletionDemo

open Finset GoldbachCircleToolkit.DirectedGramDeletion
open scoped ComplexConjugate

/-- Remove two directed edges from a three-vertex path for one energy unit. -/
theorem three_vertices (x : Fin 3 → ℂ) :
    ‖∑ p : Fin 3, x p‖ ^ 2 ≤ retained univ x {(0, 1), (1, 2)} +
      energy univ x + energy univ x := by
  let D : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
  have hd : D ⊆ (univ : Finset (Fin 3)).offDiag := by decide
  refine (row_sq_le univ x D hd).trans (add_le_add le_rfl ?_)
  simpa using cost_le_degree univ x D (d := 1) hd (by decide) (by decide)

variable {ι α : Type*} [DecidableEq α]

/-- A correlation above twice the diagonal budget forces positive signed
mass outside any row-dependent directed matching. A vertex may occur once
as a source and once as a target. -/
theorem positive_off_matching (S : Finset ι) (P : Finset α) (w : ι → ℝ) (u : ι → ℂ)
    (v : ι → α → ℂ) (D : ι → Finset (α × α))
    (hw : ∀ r ∈ S, 0 ≤ w r) (hD : ∀ r ∈ S, D r ⊆ P.offDiag)
    (hout : ∀ r ∈ S, ∀ p ∈ P, ((D r).filter (fun e => e.1 = p)).card ≤ 1)
    (hin : ∀ r ∈ S, ∀ p ∈ P, ((D r).filter (fun e => e.2 = p)).card ≤ 1)
    (large : (∑ r ∈ S, w r * ‖u r‖ ^ 2) * (2 * ∑ r ∈ S, w r * energy P (v r)) <
      ‖∑ r ∈ S, (w r : ℂ) * conj (u r) * ∑ p ∈ P, v r p‖ ^ 2) :
    0 < ∑ r ∈ S, w r * retained P (v r) (D r) := by
  have h := large.trans_le (pairing_sq_le S P w u v D hw hD)
  have hU : 0 ≤ ∑ r ∈ S, w r * ‖u r‖ ^ 2 :=
    sum_nonneg fun r hr => mul_nonneg (hw r hr) (sq_nonneg _)
  have h' := lt_of_mul_lt_mul_left h hU
  have hc : ∑ r ∈ S, w r * cost P (v r) (D r) ≤ ∑ r ∈ S, w r * energy P (v r) := by
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hw r hr)
    simpa using cost_le_degree P (v r) (D r) (hD r hr) (hout r hr) (hin r hr)
  simp only [mul_add, sum_add_distrib] at h'
  linarith only [h', hc]

end GoldbachCircleToolkit.DirectedGramDeletionDemo
