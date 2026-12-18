/-
TwoProbeSelectionKitDemo.lean

Independent implementation by ZanyDReam.
Forbid the diagonal and extract two distinct tests from the counting bound.
-/
import GoldbachCircleToolkit.TwoProbeSelectionKit

namespace GoldbachCircleToolkit.TwoProbeSelectionKit

/-- With at least `4 / α²` tests, two distinct labels retain the specified
target mass and guarantee the posterior fraction simultaneously. -/
theorem distinctTestsDemo {ι κ : Type*} (X : Finset ι) (P : Finset κ)
    (a : κ → ι → ℝ) (f w : ι → ℝ) {F α B : ℝ}
    (hf : ∀ i ∈ X, 0 ≤ f i) (hw : ∀ i ∈ X, f i ≤ w i)
    (ha : ∀ p ∈ P, ∀ i ∈ X, a p i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i ∈ X, f i = F) (hF : 0 < F) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hfirst : α * P.card * F ≤ ∑ i ∈ X, f i * (∑ p ∈ P, a p i))
    (hsecond : ∑ i ∈ X, w i * (∑ p ∈ P, a p i) ^ 2 ≤ B * (P.card : ℝ) ^ 2 * F)
    (hsize : 4 ≤ α ^ 2 * P.card) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ α ^ 2 / 4 * F ≤ pairMass X a f (p, q) ∧
      α ^ 2 / (4 * B) * pairMass X a w (p, q) ≤ pairMass X a f (p, q) := by
  classical
  have hm : 0 < (P.card : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) h]
  have hd : (P.diag.card : ℝ) ≤ α ^ 2 / 4 * (P.card : ℝ) ^ 2 := by
    rw [Finset.diag_card]
    linarith [mul_le_mul_of_nonneg_right hsize hm.le]
  have h := quarter_selection X P P.diag a f w hf hw ha hs hF hα hfirst hsecond hd
  rw [Finset.diag_card] at hd
  have hpos := hm.trans_le (hd.trans h)
  rw [Nat.cast_pos] at hpos
  obtain ⟨⟨p, q⟩, hr⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpq, hne, hmass, hratio⟩ := Finset.mem_filter.mp hr
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  exact ⟨p, hp, q, hq, fun he => hne (Finset.mem_diag.mpr ⟨hp, he⟩), hmass, hratio⟩

end GoldbachCircleToolkit.TwoProbeSelectionKit
