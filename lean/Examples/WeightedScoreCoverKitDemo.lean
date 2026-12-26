/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WeightedScoreCoverKit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! From uniform subset estimates at each slot to one simultaneous weighted cover. -/
namespace GoldbachCircleToolkit.WeightedScoreCover.Examples
open Finset

theorem common_coverDemo {P I C : Type*} [DecidableEq P] [DecidableEq I]
    (V : Finset P) (U : Finset I) (E : C → Finset (P × I))
    (s : P → I → ℝ) (a e : P → ℝ)
    (h : ∀ p ∈ V, ∀ t ⊆ U, ∑ i ∈ t, s p i ≤ a p + (t.card : ℝ) * e p)
    (ha : ∑ p ∈ V, a p ≤ 1)
    (hE : ∀ c, E c ⊆ V ×ˢ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : Finset C, (L.card : ℝ) * δ ≤ 1 ∧
      ∀ c, (∑ x ∈ E c \ L.biUnion E, max (s x.1 x.2 - e x.1) 0) ≤ δ := by
  let w : P × I → ℝ := fun x => max (s x.1 x.2 - e x.1) 0
  have hw : ∑ x ∈ V ×ˢ U, w x ≤ 1 := by
    rw [sum_product]
    exact (sum_le_sum fun p hp => ExcessBudget.excess U (s p) (h p hp)).trans ha
  obtain ⟨L, hL, hres⟩ := ScoreGreedy.exists_cover (V ×ˢ U) E w
    (fun _ _ => le_max_right _ _) hE hδ
  exact ⟨L, hL.trans hw, hres⟩

end GoldbachCircleToolkit.WeightedScoreCover.Examples
