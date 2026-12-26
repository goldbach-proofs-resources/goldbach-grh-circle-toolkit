/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProductCoordinateCutsKit

/-! Bound a heavy-label list by the matching number of its allowed supports. -/
namespace GoldbachCircleToolkit.ProductCoordinateCuts.Examples
open Finset

theorem matchingDemo {C I : Type*} (U : Finset I) (s : Finset C) (B : C → Finset I)
    (family : Finset (Finset I)) (score : C → I → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hU : ∀ c ∈ s, B c ⊆ U)
    (hvote : ∀ c ∈ s, ∀ i ∈ B c, τ < score c i)
    (hcap : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ∀ i ∈ U, score c i * score d i ≤ τ ^ 2)
    (hf : ∀ c ∈ s, B c ∈ family) (hne : ∀ c ∈ s, (B c).Nonempty) :
    s.card ≤ Packing.packingNumber family :=
  Packing.card_le family s B hf hne
    (DisjointVotes.disjoint_votes U s B score hτ hU hvote hcap)

end GoldbachCircleToolkit.ProductCoordinateCuts.Examples
