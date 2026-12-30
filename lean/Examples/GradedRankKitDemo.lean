/- Worked example for GradedRankKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.GradedRankKit
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.GradedRankExamples

theorem twoStepsDemo (K : Type) [Field K] (N : ℕ)
    (L : ℕ → Submodule K (Fin N → K)) (g : Fin 2 → ℕ)
    (h0 : L 0 = ⊥) (h2 : L 2 = ⊤)
    (hs : ∀ i : Fin 2, L i.val ≤ L (i.val + 1) ∧
      Module.finrank K (↥(L (i.val + 1)) ⧸
        ((L i.val).comap (L (i.val + 1)).subtype)) = g i) :
    N = g 0 + g 1 := by
  rw [GradedRank.filtration K N 2 L g h0 h2 hs, Fin.sum_univ_two]

end GoldbachCircleToolkit.GradedRankExamples
