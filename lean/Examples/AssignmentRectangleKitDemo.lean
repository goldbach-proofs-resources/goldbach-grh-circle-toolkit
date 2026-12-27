/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AssignmentRectangleKit

namespace GoldbachCircleToolkit.AssignmentRectangle
open Finset

/-- A margin of k times the per-entry range forces at least k units of excess. -/
theorem prescribedExcessDemo {α : Type*} [Fintype α] (R : α → α → ℝ) {U τ : ℝ}
    (hu : τ < U) (hU : ∀ i j, R i j ≤ U) (k : ℝ) (hk : 0 < k)
    (h : ∀ σ : Equiv.Perm α, (Fintype.card α : ℝ) * τ + k * (U - τ) ≤ ∑ i, R i (σ i)) :
    ∃ A B : Finset α, (∀ i ∈ A, ∀ j ∈ B, τ < R i j) ∧
      k ≤ (A.card : ℝ) + B.card - Fintype.card α := by
  obtain ⟨A, B, hAB, _, hcost⟩ := rectangle R h hU
    (lt_add_of_pos_right _ (mul_pos hk (sub_pos.mpr hu)))
  refine ⟨A, B, hAB, le_of_mul_le_mul_right ?_ (sub_pos.mpr hu)⟩
  rwa [add_sub_cancel_left] at hcost

end GoldbachCircleToolkit.AssignmentRectangle
