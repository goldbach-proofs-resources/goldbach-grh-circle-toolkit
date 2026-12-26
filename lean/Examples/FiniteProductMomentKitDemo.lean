import GoldbachCircleToolkit.FiniteProductMomentKit

/-! A signed elementary symmetric expansion truncated by degree. -/

namespace GoldbachCircleToolkit.FiniteProductMomentDemo
open Finset GoldbachCircleToolkit.FiniteProductMoment

theorem signedDegreeTailDemo {ι : Type*} (x : ι → ℝ) (s : Finset ι) (d : ℕ) :
    (d:ℝ) * |(∏ i ∈ s, (1 + x i)) -
      ∑ t ∈ s.powerset with t.card ≤ d, ∏ i ∈ t, x i| ≤
      (∏ i ∈ s, (1 + |x i|)) * ∑ i ∈ s, |x i| / (1 + |x i|) := by
  simpa [cutoff,full,location,weight] using
    absolute_tail (s:=s) (z:=fun _ => 1) x (Nat.cast_nonneg d) (fun _ _ => zero_le_one)

end GoldbachCircleToolkit.FiniteProductMomentDemo
