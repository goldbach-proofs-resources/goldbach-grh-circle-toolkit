import GoldbachCircleToolkit.FinitePackingKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.FinitePacking

/-- The interval order controls total length. The processing order `xs` can be
different. If the spare capacity exceeds the two-list tail bound for that
processing order, the greedy partition has no remainder. -/
theorem intervalPackingDemo {ι : Type*} [LinearOrder ι] (xs : List ι)
    (hn : xs.Nodup) (f g : ι → ℝ) {a b A B : ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ xs, a ≤ f i ∧ f i ≤ g i ∧ g i ≤ b)
    (hsep : ∀ i ∈ xs, ∀ j ∈ xs, i < j → g i ≤ f j)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (room : b - a + tailExcess (fun i => g i - f i) 2 xs < A + B) :
    ∃ p q : List ι, xs.Perm (p ++ q) ∧
      (p.map fun i => g i - f i).sum ≤ A ∧ (q.map fun i => g i - f i).sum ≤ B := by
  let v := fun i => g i - f i
  have total : (xs.map v).sum ≤ b - a := by
    rw [← List.sum_toFinset v hn]
    exact sum_lengths_le_of_ordered f g hab
      (fun i hi => h i (List.mem_toFinset.mp hi))
      (fun i hi j hj => hsep i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj))
  obtain ⟨p, q, r, perm, hp, hq, _, hr⟩ := exists_partition_with_tail_bounds v xs ha hb
  rcases hr with rfl | unused
  · exact ⟨p, q, by simpa using perm, hp, hq⟩
  have nonneg : 0 ≤ (r.map v).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hix : i ∈ xs := perm.mem_iff.mpr (List.mem_append_right _ hi)
    exact sub_nonneg.mpr (h i hix).2.1
  have parts := (perm.map v).sum_eq
  simp only [List.map_append, List.sum_append] at parts
  change b - a + tailExcess v 2 xs < A + B at room
  linarith only [total, parts, nonneg, unused, room]

end GoldbachCircleToolkitExamples
