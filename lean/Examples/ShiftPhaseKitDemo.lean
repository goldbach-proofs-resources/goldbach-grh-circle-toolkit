/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ShiftPhaseKit

namespace GoldbachCircleToolkit.ShiftPhase
open Finset

open scoped ComplexConjugate

variable {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
  (K : α → β → ℂ)
  (orth : ∀ k l, ∑ h, conj (K h k) * K h l = if k = l then (Fintype.card α : ℂ) else 0)
  (c model : β → ℂ)
include orth

/-- Full-shift mean-square error for any model. -/
theorem meanSquareErrorDemo :
    (∑ h, ‖(∑ k, K h k * c k) - ∑ k, K h k * model k‖ ^ 2) / (Fintype.card α : ℝ) =
      ∑ k, ‖c k - model k‖ ^ 2 := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [div_eq_iff hn, mul_comm]
  simpa only [mul_sub, sum_sub_distrib] using
    parseval K orth (fun k => c k - model k)

/-- Extract a shift with error at least the mean-square scale. -/
theorem witnessShiftDemo :
    ∃ h, (∑ k, ‖c k - model k‖ ^ 2) ≤
      ‖(∑ k, K h k * c k) - ∑ k, K h k * model k‖ ^ 2 := by
  let err := fun h => ‖(∑ k, K h k * c k) - ∑ k, K h k * model k‖ ^ 2
  obtain ⟨h, _, hm⟩ := exists_max_image univ err univ_nonempty
  refine ⟨h, ?_⟩
  rw [← meanSquareErrorDemo K orth c model, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hsum : ∑ i, err i ≤ ∑ _i : α, err h := sum_le_sum hm
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm] at hsum
  exact hsum

end GoldbachCircleToolkit.ShiftPhase
