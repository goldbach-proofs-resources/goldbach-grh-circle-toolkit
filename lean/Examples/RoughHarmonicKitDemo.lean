import GoldbachCircleToolkit.RoughHarmonicKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.RoughHarmonic

/-- Including the unit in the rough set saves one in the prime reciprocal bound. -/
theorem primeReciprocalIntervalDemo (s r : ℕ) (hs : 0 < s) :
    (∑ p ∈ (Ioc s (s^r)).filter Nat.Prime, (1 : ℝ) / p) ≤ r := by
  let P := (Ioc s (s^r)).filter Nat.Prime
  have h1 : 1 ∉ P := fun h => Nat.not_prime_one (mem_filter.mp h).2
  have hsub : insert 1 P ⊆ roughUpTo s (s^r) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.one_pos, Nat.pow_pos hs⟩, Or.inl rfl⟩
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    obtain ⟨hsp, hpY⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hpY⟩,
      Or.inr (hprime.minFac_eq.symm ▸ hsp)⟩
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / n) hsub
    (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))).trans (rough_reciprocal_pow s r)
  rw [sum_insert h1, Nat.cast_one, div_one, add_comm] at h
  exact le_of_add_le_add_right h

end GoldbachCircleToolkitExamples
