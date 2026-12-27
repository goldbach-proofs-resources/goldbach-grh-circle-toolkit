/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ThresholdStabilityKit

namespace GoldbachCircleToolkit.ThresholdStability

open Finset

/-- Select a threshold for signed correlations before perturbing either factor.
Only the original left factor and the new right factor need radius bounds. -/
theorem simultaneousPairDemo {I : Type*} (s : Finset I) (T : Finset ℝ)
    (g h : I → ℂ) (w : I → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2 * δ ≤ |t - u|) (hne : T.Nonempty)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ R) :
    ∃ t ∈ T, ∀ u v : I → ℂ, (∀ i ∈ s, ‖v i‖ ≤ R) →
      (∑ i ∈ s with min (pair (g i) (h i)) (pair (u i) (v i)) ≤ t ∧
        t ≤ max (pair (g i) (h i)) (pair (u i) (v i)), w i) ≤
      (∑ i ∈ s, w i) / T.card +
        (2 * R ^ 2 * ∑ i ∈ s, w i * (‖g i - u i‖ ^ 2 + ‖h i - v i‖ ^ 2)) / δ ^ 2 := by
  obtain ⟨t, ht, bound⟩ := simultaneous_real s T (fun i => pair (g i) (h i)) w hδ hw hsep hne
  refine ⟨t, ht, fun u v hv => (bound (fun i => pair (u i) (v i))).trans ?_⟩
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (pair_perturbation s w g u h v hw hg hv) (sq_nonneg _))

end GoldbachCircleToolkit.ThresholdStability
