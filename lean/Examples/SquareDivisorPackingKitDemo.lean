import GoldbachCircleToolkit.SquareDivisorPackingKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.SquareDivisorPacking
open scoped Classical

/-- Count each integer in `[1, N]` once, even when several large squares divide it. -/
theorem squareDivisorCountDemo (N z : ℕ) (hz : 1 ≤ z) :
    ((Icc 1 N).filter fun n => ∃ q : ℕ, z < q ∧ q * q ∣ n).card ≤ N / z := by
  rw [Nat.le_div_iff_mul_le hz, Nat.mul_comm]
  apply square_packing _ id hz (fun _ _ _ _ he => he)
  intro n hn
  obtain ⟨hi, hq⟩ := mem_filter.mp hn
  exact ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2, hq⟩

end GoldbachCircleToolkitExamples
