/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SparseRankWitnessKit

/-! A family of overlapping windows with independent local zero spaces. -/

namespace GoldbachCircleToolkit.SparseRankWitness.Demo

open Module Finset

/-- Omit one label at a time. The cost of combining the windows is
independent of the number of labels and the ambient dimension. -/
theorem leave_one_out {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] (A : α → V →ₗ[K] Dual K V)
    (Y : α → Submodule K V) {k : ℕ} (size : 2 * k + 1 < Fintype.card α)
    (cost : ∀ i, finrank K V - finrank K (Y i) ≤ k)
    (zero : ∀ i a, a ≠ i → ∀ x ∈ Y i, ∀ y ∈ Y i, A a x y = 0) :
    finrank K (LinearMap.range (∑ a, A a)) ≤ 2 * k := by
  classical
  refine rank_le_of_local_vanishing (fun i => univ.erase i) A Y ?_ cost ?_
  · intro t ht
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < (univ : Finset α).card from ht.trans_lt size)
    exact ⟨i, fun a ha => mem_erase.mpr ⟨fun e => hi (e ▸ ha), mem_univ _⟩⟩
  · exact fun i a ha => zero i a (mem_erase.mp ha).1

end GoldbachCircleToolkit.SparseRankWitness.Demo
