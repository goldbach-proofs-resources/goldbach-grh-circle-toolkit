/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ConditionalMatrixTestKit

/-! Condition on the visible row information, choose a direction, then sum. -/
namespace GoldbachCircleToolkit.ConditionalMatrixTest.Examples
open Finset
open scoped ComplexConjugate

theorem adaptive_boundDemo {D I : Type*} (s : Finset D) (t : Finset I)
    (μ E γ : D → ℝ) (M : D → I → I → ℂ) (z : D → I → ℂ)
    {c G δ : ℝ}
    (hμ : ∀ d ∈ s, 0 ≤ μ d) (hm : ∑ d ∈ s, μ d ≤ 1)
    (hδ : 0 ≤ δ) (hv : ∑ d ∈ s, μ d * γ d ^ 2 ≤ δ ^ 2)
    (hG : 0 ≤ G)
    (hz : ∀ d ∈ s, ∑ i ∈ t, ‖z d i‖ ^ 2 ≤ 1)
    (hn : ∀ d ∈ s, 0 ≤ c * E d + G * γ d)
    (hM : ∀ d ∈ s, (∑ i ∈ t, ∑ j ∈ t, ‖M d i j‖ ^ 2) ≤
      (c * E d + G * γ d) ^ 2) :
    (∑ d ∈ s, μ d * ‖∑ i ∈ t, ∑ j ∈ t, conj (z d i) * M d i j * z d j‖) ≤
      c * (∑ d ∈ s, μ d * E d) + G * δ := by
  refine AdaptiveTransfer.average s μ E _ γ hμ hm hδ hv hG ?_
  intro d hd
  exact le_of_sq_le_sq ((AdaptiveTransfer.quadratic t (z d) (M d)
    (hz d hd)).trans (hM d hd)) (hn d hd)

end GoldbachCircleToolkit.ConditionalMatrixTest.Examples
