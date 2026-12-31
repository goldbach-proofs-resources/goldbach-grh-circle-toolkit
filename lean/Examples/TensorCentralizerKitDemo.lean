/- Worked example for TensorCentralizerKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.TensorCentralizerKit

namespace GoldbachCircleToolkit.TensorCentralizerExamples

open TensorCentralizer

theorem permExpansionDemo {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (A : Matrix (W d m) (W d m) K)
    (h : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → A * powMat m g = powMat m g * A) :
    ∃ c : Equiv.Perm (Fin m) → K,
      A = ∑ σ, c σ • permMat K d σ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (sw A h)
  exact ⟨c,hc.symm⟩

end GoldbachCircleToolkit.TensorCentralizerExamples
