import GoldbachCircleToolkit.MixedTailSumKit

/-! Applications by allezgavin with OpenAI Codex, Apache-2.0. -/

noncomputable section
namespace GoldbachCircleToolkit.MixedTailSumKit
open Finset Real
open scoped Classical

variable {α : Type*}

/-- On each sample stop the dyadic sum at a different index.
Quadratic growth of the slice constants costs one uniform factor. -/
theorem stoppedDyadicDemo :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset α) (r : α → ℕ) (f : ℕ → α → ℝ)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ i, ∀ y : ℝ, 0 < y →
        above (s.filter fun x => i < r x) (f i) y ≤
          ((i : ℝ) + 1) ^ 2 * (A / y ^ 2 + B / √y)) →
      ∀ t : ℝ, 0 < t → above s (fun x => ∑ i ∈ range (r x), (1 / 2 : ℝ) ^ i * f i x) t ≤
        K * (A / t ^ 2 + B / √t) := by
  obtain ⟨K, hK, mix⟩ := polynomial_tail (α := α) (q := 4 / 5) (ρ := 1 / 2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro s r f A B ha hb h
  exact mix s (fun x => range (r x)) f A B ha hb (by simpa only [mem_range] using h)

/-- For decay by a factor of eight and uniform slice estimates, both
constants are explicit. No common truncation index is needed. -/
theorem uniformConstantsDemo (s : Finset α) (u : α → Finset ℕ) (f : ℕ → α → ℝ)
    {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t)
    (h : ∀ i, ∀ y : ℝ, 0 < y →
      above (s.filter fun x => i ∈ u x) (f i) y ≤ A / y ^ 2 + B / √y) :
    above s (fun x => ∑ i ∈ u x, (1 / 8 : ℝ) ^ i * f i x) t ≤
      (16 / 15 * A) / (t / 2) ^ 2 + (2 * B) / √(t / 2) := by
  have hp : HasSum (fun i : ℕ => A * ((1 / 2 : ℝ) ^ 4) ^ i) (16 / 15 * A) := by
    convert (hasSum_geometric_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 4) (by norm_num)).mul_left A using 1
    ring
  have hq : HasSum (fun i : ℕ => B * (1 / 2 : ℝ) ^ i) (2 * B) := by
    convert (hasSum_geometric_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left B using 1
    ring
  rw [show t / 2 = (1 - (1 / 2 : ℝ)) * t by ring]
  exact geometric_tail s u f (fun _ => A) (fun _ => B) ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => ha) (fun _ => hb) hp hq h

end GoldbachCircleToolkit.MixedTailSumKit
end
