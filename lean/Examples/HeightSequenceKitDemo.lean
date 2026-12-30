import GoldbachCircleToolkit.HeightSequenceKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.HeightSequence

theorem heightSequenceDemo :
    ∃ lower upper : ℕ → ℝ, (∀ n : ℕ, lower n < 0 ∧ 0 < upper n) ∧
      Filter.Tendsto lower Filter.atTop Filter.atBot ∧ Filter.Tendsto upper Filter.atTop Filter.atTop := by
  have hFind : ∀ T : ℝ, (1 ≤ T ∨ T + 1 ≤ -1) → ∃ u ∈ Set.Icc T (T + 1), True :=
    fun T _ ↦ ⟨T, ⟨le_refl T, by linarith⟩, trivial⟩
  obtain ⟨lower, upper, _, hSign, _, hlow, hupp, _, _⟩ := exists_height_sequences (fun _ ↦ True) hFind
  exact ⟨lower, upper, hSign, hlow, hupp⟩

end GoldbachCircleToolkitExamples
