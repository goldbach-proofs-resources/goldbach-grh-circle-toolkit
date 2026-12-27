/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ForbiddenSpectrumKit

/-! Combining different primitive frequency blocks on the very same input. -/
namespace GoldbachCircleToolkit.ForbiddenSpectrum.Examples
open Finset

/-- Collect exact variances over frequency blocks of different sizes. -/
theorem sharedTwistsDemo {D I X : Type*} [Fintype I] [Fintype X]
    (S : Finset D) (A : D → Type*) [∀ d, Fintype (A d)] [∀ d, Nonempty (A d)]
    (Z : I → X → ℂ) (χ : ∀ d, A d → I → ℂ) (ψ : ∀ d, A d → X → ℂ) (s : D → ℝ)
    (hs : ∀ d ∈ S, s d ^ 2 = 1)
    (hc : ∀ d ∈ S, ∀ i x, Z i x ≠ 0 → ∑ a, χ d a i * ψ d a x = (s d : ℂ))
    (hp : ∀ d ∈ S, ∀ a x, ‖ψ d a x‖ = 1) {B : ℝ}
    (hB : (∑ d ∈ S, ∑ a, ∑ x, ‖∑ i, Z i x * χ d a i‖ ^ 2) ≤ B) :
    (∑ d ∈ S, 1 / (Fintype.card (A d) : ℝ)) * (∑ x, ‖∑ i, Z i x‖ ^ 2) +
      (∑ d ∈ S, ∑ x, ∑ a, ‖(∑ i, Z i x * χ d a i) * ψ d a x -
        (s d / (Fintype.card (A d) : ℝ)) • (∑ i, Z i x)‖ ^ 2) ≤ B := by
  exact SieveBudget.budget
    (φ := fun d => (Fintype.card (A d) : ℝ))
    (fun d hd => PrimitiveBridge.identity Z (χ d) (ψ d) (s d)
      (hs d hd) (hc d hd) (hp d hd)) hB

end GoldbachCircleToolkit.ForbiddenSpectrum.Examples
