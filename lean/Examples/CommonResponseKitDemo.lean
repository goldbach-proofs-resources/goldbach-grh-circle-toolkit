/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CommonResponseKit

namespace GoldbachCircleToolkit.CommonResponse
open Finset

open CommonCenter WeakGram

/-- The input is tested only on the equal mixture of the separated subfamily.
The gain is measured after subtracting the uniform approximation error. -/
theorem separatedDemo {I Ω : Type*} [Fintype I] [Nonempty I]
    (S : Finset Ω) (μ : Ω → ℝ) (F : Ω → ℂ) (γ : I → Ω → ℂ)
    (w : I → ℝ) (hw : ∀ i, w i = 1 / (Fintype.card I : ℝ))
    {U δ ε c : ℝ} (he : ε < δ)
    (hp : ∀ p ∈ S, 0 ≤ μ p) (hn : ∑ p ∈ S, μ p = 1)
    (hF : ∀ p ∈ S, ‖F p‖ ≤ 1)
    (hd : ∀ i, mean S μ γ i i ≤ 1)
    (ho : ∀ i j, i ≠ j → mean S μ γ i j ≤ c)
    (hu : U ≤ (∑ p ∈ S, μ p * ‖F p - center (blend w γ p)‖) + ε)
    (hr : 1 + δ ≤ (∑ p ∈ S, μ p * (F p * blend w γ p).re) + U) :
    (Fintype.card I : ℝ) * (2 * (δ - ε) + (δ - ε) ^ 2 - c) ≤ 1 - c := by
  have hpos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw0 (i : I) : 0 ≤ w i := by rw [hw]; exact div_nonneg zero_le_one hpos.le
  have hw1 : ∑ i, w i = 1 := by
    simp only [hw, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hpos.ne'
  have hw2 : ∑ i, w i ^ 2 = 1 / (Fintype.card I : ℝ) := by
    calc
      _ = ∑ i, w i * (1 / (Fintype.card I : ℝ)) := by
        apply sum_congr rfl
        intro i _
        rw [hw, pow_two]
      _ = _ := by rw [← sum_mul, hw1, one_mul]
  have hx := WeakWitness.energy S μ F (blend w γ) hp hn hF hu hr he
  rw [WeakGram.expand] at hx
  have hy := hx.trans (WeakMixture.gram_le w (mean S μ γ) hw0 hw1 hd ho)
  rw [hw2, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ hpos, mul_comm] at hy
  exact hy

/-- The Newton error bound already applies to every mixture in the unit disk. -/
theorem newtonDiskDemo (T : ℂ) (hT : ‖T‖ ≤ 1) (n : ℕ) :
    1 / Real.sqrt (1 - (1 - ‖T‖ ^ 2) / 2) -
      (Newton.P n).eval ((1 - ‖T‖ ^ 2) / 2) ≤ 2 * (1/2 : ℝ)^(2^n) := by
  have h : ‖T‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg T) hT 2
  exact (Newton.error n _ (by linarith) (by linarith [sq_nonneg ‖T‖])).2

end GoldbachCircleToolkit.CommonResponse
