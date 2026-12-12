import GoldbachCircleToolkit.HaarFrequencyFiberKit

open GoldbachCircleToolkit.HaarFrequencyFiber MeasureTheory Finset

namespace GoldbachCircleToolkitExamples

/-- Two copies of a frequency may reinforce or cancel each other. -/
theorem haarFrequencyFiberCancelDemo (n : ℤ) (a : Fin 2 → ℂ) :
    (∫ x : UnitAddCircle, ‖∑ i : Fin 2, a i * fourier n x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖a 0 + a 1‖ ^ 2 := by
  rw [energy_eq_sum_fibers univ (fun _ : Fin 2 => n) a]
  rw [image_const univ_nonempty, sum_singleton]
  simp [Fin.sum_univ_two]

/-- For two coefficients per integer, no bound on the size of the frequency
set is needed in the multiplicity factor. -/
theorem haarFrequencyFiberMultiplicityDemo (s : Finset ℤ) (a : ℤ × Fin 2 → ℂ)
    (S : Set UnitAddCircle) :
    (∫ x in S, ‖∑ i ∈ s ×ˢ (univ : Finset (Fin 2)),
      a i * fourier i.1 x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        2 * ∑ i ∈ s ×ˢ (univ : Finset (Fin 2)), ‖a i‖ ^ 2 := by
  apply set_energy_le_of_multiplicity _ Prod.fst
  intro n _
  have h : ((s ×ˢ (univ : Finset (Fin 2))).filter fun i => i.1 = n) ⊆
      ({n} : Finset ℤ) ×ˢ (univ : Finset (Fin 2)) := by
    intro i hi
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2, mem_univ _⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans (by simp)

end GoldbachCircleToolkitExamples
