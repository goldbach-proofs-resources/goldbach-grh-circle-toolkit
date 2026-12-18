import GoldbachCircleToolkit.FourCornerPhaseKit

/-! The case of opposite products and a weighted application. -/

namespace GoldbachCircleToolkit.FourCornerPhaseDemo

open GoldbachCircleToolkit.FourCornerPhase

/-- With opposite diagonal products the cross term vanishes exactly. -/
theorem opposite_products {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a * d = -(b * c)) :
    ‖a - b - c + d‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 = 8 := by
  have hw : a * d = b * c * (-1) := by simpa using h
  have hx := abs_cross_eq ha hb hc hd hw
  simp only [add_neg_cancel, norm_zero, mul_zero, abs_eq_zero] at hx
  have h₁ := split_pair a d
  have h₂ := split_pair b c
  rw [ha, hd] at h₁
  rw [hb, hc] at h₂
  linarith only [hx, h₁, h₂]

/-- The bound of eight for opposite products is attained. -/
theorem attain_eight :
    ∃ a b c d : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧
      a * d = -(b * c) ∧ ‖a - b - c + d‖ ^ 2 = 8 := by
  simpa using exists_eq_sharp_envelope (w := (-1 : ℂ)) (by simp)

/-- A family of ratios may vary freely inside the disk centered at -1. -/
theorem weighted_cap {ι : Type*} (s : Finset ι) (r : ι → ℝ) (a b c d w : ι → ℂ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (ha : ∀ i ∈ s, ‖a i‖ = 1) (hb : ∀ i ∈ s, ‖b i‖ = 1)
    (hc : ∀ i ∈ s, ‖c i‖ = 1) (hd : ∀ i ∈ s, ‖d i‖ = 1)
    (hw : ∀ i ∈ s, a i * d i = b i * c i * w i)
    {δ : ℝ} (hδ : ∀ i ∈ s, ‖1 + w i‖ ≤ δ) :
    ∑ i ∈ s, r i * ‖a i - b i - c i + d i‖ ^ 2 ≤ (∑ i ∈ s, r i) * (8 + 4 * δ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i hi)
  have h := sharp_envelope (ha i hi) (hb i hi) (hc i hi) (hd i hi) (hw i hi)
  linarith only [h, hδ i hi]

end GoldbachCircleToolkit.FourCornerPhaseDemo
