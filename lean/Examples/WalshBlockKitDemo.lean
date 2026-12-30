import GoldbachCircleToolkit.WalshBlockKit

/-!
Examples by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.WalshBlockKit

/-- Four independent triples give a fourth moment strictly larger than two. -/
theorem fourBlocksDemo :
    ∃ f : (Fin 4 → Block) → ℝ, (∀ x, |f x| = 1) ∧
      moment 4 f = 1 ∧ 2 < moment 4 (cutoff 4 f) := by
  obtain ⟨hb, hi, ho⟩ := majority_moments (Fin 4)
  refine ⟨_, hb, hi, ?_⟩
  rw [Fintype.card_fin] at ho
  rw [ho]
  norm_num

/-- With no blocks the constant coefficient is the entire expansion. -/
theorem emptyBlocksDemo (f : (Fin 0 → Block) → ℝ) : cutoff 0 f = f := by
  funext x
  simpa [cutoff] using walsh_inversion f x

end GoldbachCircleToolkit.WalshBlockKit
