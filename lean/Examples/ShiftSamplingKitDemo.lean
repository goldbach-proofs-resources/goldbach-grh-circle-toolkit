/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ShiftSamplingKit

namespace GoldbachCircleToolkit.ShiftSampling
open Finset

/-- At twice a positive total cap, one gets an explicit cardinality bound.
The row masses here are exactly the dual constants. -/
theorem twiceCapDemo {V H : Type*} [Fintype V] [Fintype H]
    (A B : V → ℝ) (z : V → H → ℂ) (ha : ∀ v, 0 ≤ A v) (hb : ∀ v, 0 ≤ B v)
    (ht : 0 < ∑ v, B v)
    (dual : ∀ v, ∀ a : H → ℝ, (∀ h, 0 ≤ a h) →
      ∑ h, a h * ‖z v h‖ ≤ A v * Real.sqrt (∑ h, a h ^ 2) + B v * ∑ h, a h) :
    ((univ.filter fun h => 2 * (∑ v, B v) ≤ ∑ v, ‖z v h‖).card : ℝ) ≤
      (∑ v, A v) ^ 2 / (∑ v, B v) ^ 2 := by
  have h := clipped_exceptional A A A B z zero_le_one ha ha hb le_rfl le_rfl le_rfl
    (fun v => by rw [one_mul, sq]) dual (show (∑ v, B v) ≤ 2 * ∑ v, B v by linarith)
  rw [one_mul, two_mul, add_sub_cancel_right, mul_comm, ← sq] at h
  rw [two_mul]
  exact (le_div_iff₀ (pow_pos ht 2)).mpr h

end GoldbachCircleToolkit.ShiftSampling
