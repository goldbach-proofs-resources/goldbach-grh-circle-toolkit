import GoldbachCircleToolkit.GridLinearRoundingKit

open Finset GoldbachCircleToolkit.GridRounding
open scoped Classical

/-- When the sum is a multiple of the mesh, round *every* entry to a neighbouring
grid point with no change in the sum. This works for signed inputs as well. -/
theorem gridLinearRoundingKitDemo {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (total : OnGrid N (∑ i, x i)) :
    ∃ y : ι → ℝ, (∀ i, InCell N (x i) (y i)) ∧ (∑ i, y i) = (∑ i, x i) ∧
      ∀ i, OnGrid N (y i) := by
  obtain ⟨y, hcell, hm, hcount⟩ := exists_rounding hN x (fun _ (_ : Unit) => 1)
  have hsum : ∑ i, y i = ∑ i, x i := by simpa using hm ()
  refine ⟨y, hcell, hsum, fun i => ?_⟩
  by_contra hoff
  rw [Fintype.card_unit] at hcount
  have others (j : ι) (hj : j ∈ univ.erase i) : OnGrid N (y j) := by
    by_contra hj'
    exact (mem_erase.mp hj).1 (card_le_one.mp hcount
      j (mem_filter.mpr ⟨mem_univ _, hj'⟩) i (mem_filter.mpr ⟨mem_univ _, hoff⟩))
  have hrest : OnGrid N (∑ j ∈ univ.erase i, y j) := by
    refine Finset.sum_induction (fun j => y j) (OnGrid N) ?_ ?_ others
    · rintro a b ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u + v, by rw [Int.cast_add, hu, hv, mul_add]⟩
    · exact ⟨0, by simp⟩
  obtain ⟨u, hu⟩ := total
  obtain ⟨v, hv⟩ := hrest
  apply hoff
  refine ⟨u - v, ?_⟩
  rw [Int.cast_sub, hu, hv, ← hsum, ← sum_erase_add _ y (mem_univ i), mul_add,
    add_sub_cancel_left]
