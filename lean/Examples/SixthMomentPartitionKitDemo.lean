import GoldbachCircleToolkit.SixthMomentPartitionKit

open Finset MeasureTheory GoldbachCircleToolkit.SixthMomentPartition

namespace GoldbachCircleToolkitExamples

/-- A common local loss gives a cubic dependence on the number of blocks,
even when the masses differ. -/
theorem sixthMomentUniformLossDemo {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddCircle → ℂ) (hf : ∀ i ∈ s, Continuous (f i))
    (mass : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ mass i)
    (h : ∀ i ∈ s, (∫ x, ‖f i x‖ ^ 6 ∂AddCircle.haarAddCircle) ≤ mass i ^ 3) :
    (∫ x, ‖∑ i ∈ s, f i x‖ ^ 6 ∂AddCircle.haarAddCircle) ≤
      (s.card : ℝ) ^ 3 * (∑ i ∈ s, mass i) ^ 3 := by
  have hs (i) (hi : i ∈ s) : MemLp (f i) 6 AddCircle.haarAddCircle :=
    (hf i hi).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := integral_sum_le s f (fun _ => 1) mass (by simp) hm hs
    (fun i hi => by simpa using h i hi)
  simpa [mul_pow] using ht

end GoldbachCircleToolkitExamples
