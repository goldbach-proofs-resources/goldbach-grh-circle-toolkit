/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WeakTestSelectionKit

namespace GoldbachCircleToolkit.WeakTestSelection
open Finset

/-- When the measured energy clears both budgets, the original high-score
coordinates carry at least half of it. Here x is the reciprocal score. -/
theorem halfEnergyDemo {I : Type*} (s : Finset I) (a b d x : I → ℝ) {t A B W : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hd : ∀ i ∈ s, d i ≤ a i + b i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ht : 0 < t) (hA : ∑ i ∈ s, x i * a i ≤ A)
    (hB : ∑ i ∈ s, b i ^ 2 ≤ B ^ 2) (hB0 : 0 ≤ B)
    (hW : 0 ≤ W) (hd0 : ∀ i ∈ s, 0 ≤ d i) (hdW : ∀ i ∈ s, d i ≤ W)
    (h : W * t * A + B * Real.sqrt (∑ i ∈ s, d i ^ 2) ≤ (∑ i ∈ s, d i ^ 2) / 2) :
    (∑ i ∈ s, d i ^ 2) / 2 ≤ ∑ i ∈ s with x i * t < 1, d i ^ 2 := by
  linarith only [h, WeakMass.dispersion s a b d x ha hb hd hx ht hA hB hB0 hW hd0 hdW]

/-- Every family with unit row budgets and second moment at least one quarter
has a column of height at least one quarter touching weight at least one sixteenth. -/
theorem sharedColumnDemo {I K : Type*} [Fintype K] (s : Finset I)
    (w : I → ℝ) (a : I → K → ℝ) (Y : K → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (ha : ∀ i ∈ s, ∀ k, 0 ≤ a i k) (hY : ∀ k, 0 ≤ Y k)
    (hA : ∀ i ∈ s, ∑ k, a i k ≤ 1) (hD : ∀ i ∈ s, ∑ k, a i k ^ 2 ≤ 1)
    (hB : ∑ k, Y k ^ 2 ≤ 1)
    (hm : 1 / 4 ≤ ∑ i ∈ s, w i * (∑ k, a i k * Y k) ^ 2) :
    ∃ k, 1 / 4 ≤ Y k ∧ 1 / 16 ≤ ∑ i ∈ s with a i k ≠ 0, w i := by
  have hcut : (1 : ℝ) * (1 / 4) ≤ Real.sqrt (1 / 4) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h := WeakBucket.extract_at s w a Y hw hw1 ha hY hA hD hB
    (by norm_num : (0 : ℝ) < 1 / 4) hm (by norm_num) hcut
  norm_num at h
  exact h

end GoldbachCircleToolkit.WeakTestSelection
