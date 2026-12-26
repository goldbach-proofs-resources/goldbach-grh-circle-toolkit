/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProductFiberVarianceKit

namespace GoldbachCircleToolkit.ProductFiberVariance
open Finset

/-- The product totals have centered energy at most the group order times the input energy. -/
theorem productTotalsDemo {G : Type*} [Fintype G] [Group G] (T : G → G → ℂ) :
    let n := (Fintype.card G : ℝ)
    let C := fun y => ∑ a, T a (a⁻¹ * y)
    let m := ∑ y, C y
    (∑ y, ‖C y - n⁻¹ • m‖ ^ 2) ≤ n * ∑ a, ∑ b, ‖T a b - (n ^ 2)⁻¹ • m‖ ^ 2 := by
  intro n C m
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq]
  have h := product T
  dsimp only at h
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))) h.ge

end GoldbachCircleToolkit.ProductFiberVariance
