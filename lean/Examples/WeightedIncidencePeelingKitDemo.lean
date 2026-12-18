import GoldbachCircleToolkit.WeightedIncidencePeelingKit

/-! Cascading deletion leaves precisely the isolated edge. -/

namespace GoldbachCircleToolkit.WeightedIncidencePeelingKit.Examples

open Finset

abbrev edges : Finset ℕ := {0, 1, 2}
abbrev rows : Finset ℕ := {0, 1}
abbrev hit (v e : ℕ) := e = 1 ∨ (v = 0 ∧ e = 0)

/-- Row 1 forces edge 1 out. Row 0 then loses edge 0. Edge 2 is isolated. -/
theorem cascadeDemo :
    ∃ K ⊆ edges, Stable hit (fun _ => 1) (fun _ => 1) K rows ∧
      (∑ _e ∈ edges \ K, (1 : ℝ)) ≤ 2 ∧ K = {2} := by
  obtain ⟨K, sub, stable, cost, greatest⟩ := exists_greatest_stable hit
    (fun _ => 1) (fun _ => 1) edges rows
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
  refine ⟨K, sub, stable, ?_, ?_⟩
  · simpa [rows, one_add_one_eq_two] using cost
  have no_one : 1 ∉ K := by
    intro h
    have eq : K.filter (hit 1) = {1} := by
      ext e
      simp [hit]
      exact fun he => he.symm ▸ h
    have hs := stable 1 (by decide)
    rw [eq] at hs
    simpa using hs (singleton_nonempty _)
  have no_zero : 0 ∉ K := by
    intro h
    have eq : K.filter (hit 0) = {0} := by
      ext e
      simp only [mem_filter, hit, mem_singleton]
      constructor
      · rintro ⟨he, rfl | ⟨_, rfl⟩⟩ <;> first | rfl | contradiction
      exact fun he => he.symm ▸ ⟨h, Or.inr ⟨trivial, rfl⟩⟩
    have hs := stable 0 (by decide)
    rw [eq] at hs
    simpa using hs (singleton_nonempty _)
  apply Subset.antisymm
  · intro e he
    have h := sub he
    simp only [edges, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> first | contradiction | exact mem_singleton_self _
  · apply greatest _ (by decide)
    intro v _ hn
    obtain ⟨e, he⟩ := hn
    obtain ⟨he, hh⟩ := mem_filter.mp he
    have : e = 2 := mem_singleton.mp he
    simp [hit, this] at hh

end GoldbachCircleToolkit.WeightedIncidencePeelingKit.Examples
