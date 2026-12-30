/- A cover in the partition lattice, by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.PartitionMergeKit

namespace GoldbachCircleToolkit.PartitionMergeExamples

open PartitionMerge

/-- A partition between a partition and an elementary merge is an endpoint. -/
theorem coverDemo {n : ℕ} {R S : Rel n} (i j : I n)
    (h : R ≤ S) (k : S ≤ R ⊔ atom i j) : S = R ∨ S = R ⊔ atom i j := by
  by_cases h₀ : R i j
  · rw [sup_eq_left.mpr (atom_le.mpr h₀)] at k
    exact Or.inl (le_antisymm k h)
  rcases h.eq_or_lt with e | lt
  · exact Or.inl e.symm
  · exact Or.inr (eq_of_rk k (by rw [rk_merge h₀]; exact rk_strict lt))

end GoldbachCircleToolkit.PartitionMergeExamples
