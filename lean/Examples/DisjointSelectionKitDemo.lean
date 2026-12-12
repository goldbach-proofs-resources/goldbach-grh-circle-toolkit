import GoldbachCircleToolkit.DisjointSelectionKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.DisjointSelection

/-- Pick two fresh points from every interval, even when their left endpoints coincide. -/
theorem disjointSelectionDemo (a : ℕ → ℕ) :
    ∃ f : ℕ → Finset ℕ, (∀ i, f i ⊆ Ico (a i) (a i + 2 * (i + 1)) ∧ (f i).card = 2) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  let I (i : ℕ) := Ico (a i) (a i + 2 * (i + 1))
  let A (i : ℕ) : Set (Finset ℕ) := {s | s ⊆ I i ∧ s.card = 2}
  have supply (i : ℕ) (U : Finset ℕ) (hU : U.card ≤ i * 2) :
      ∃ s ∈ A i, s.card ≤ 2 ∧ Disjoint s U := by
    have hsize : (I i).card = 2 * (i + 1) := by simp [I]
    have h : 2 ≤ (I i \ U).card := (show 2 ≤ (I i).card - U.card by omega).trans
      (le_card_sdiff U (I i))
    obtain ⟨s, hs, hc⟩ := exists_subset_card_eq h
    exact ⟨s, ⟨hs.trans sdiff_subset, hc⟩, hc.le,
      disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (hs hx)).2⟩
  obtain ⟨f, hf, hd⟩ := disjoint_selection 2 A supply
  exact ⟨f, fun i ↦ (hf i).1, hd⟩

end GoldbachCircleToolkitExamples
