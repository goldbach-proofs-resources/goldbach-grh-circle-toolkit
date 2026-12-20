import GoldbachCircleToolkit.SortedPairSumKit

open Finset GoldbachCircleToolkit.SortedPairSum
open scoped Classical
set_option maxHeartbeats 1000000

namespace GoldbachCircleToolkit.Examples.SortedPairSum

/-- Unequal coefficient sequences require the transposed kernel as well
as the transposed, asymmetric cutoff in the second triangle. -/
theorem asymmetric_complex_split (s : Finset ℕ) (X : ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ s.filter (fun n => 3*m ≤ n+2 ∧ m*n ≤ X), a m*b n) =
      (∑ m ∈ s, ∑ n ∈ s.filter (fun n => (3*m ≤ n+2 ∧ m*n ≤ X) ∧ m ≤ n), a m*b n)+
        (∑ m ∈ s, ∑ n ∈ s.filter (fun n => (3*n ≤ m+2 ∧ n*m ≤ X) ∧ m < n), a n*b m) := by
  simpa only [Finset.sum_filter] using
    (sum_split s (fun m n : ℕ => 3*m ≤ n+2 ∧ m*n ≤ X) (fun m n => a m*b n))

/-- A concrete unequal pair of off-diagonal weights rules out replacing
the decomposition by twice one of its triangles. -/
theorem asymmetric_triangle_value : (∑ m ∈ ({1,2} : Finset ℕ),
    ∑ n ∈ ({1,2} : Finset ℕ).filter (fun n => m < n), (m+3*n : ℕ)) = 7 := by
  norm_num [Finset.sum_filter]

/-- Known bounds for the two different orientations can be combined
without asserting selector symmetry. -/
theorem asymmetric_norm_aggregation (s : Finset ℕ) (K : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℂ)
    (B C : ℕ → ℝ)
    (hB : ∀ m ∈ s, ‖∑ n ∈ s.filter (fun n => K m n ∧ m ≤ n), F m n‖ ≤ B m)
    (hC : ∀ m ∈ s, ‖∑ n ∈ s.filter (fun n => K n m ∧ m < n), F n m‖ ≤ C m) :
    ‖∑ m ∈ s, ∑ n ∈ s.filter (K m), F m n‖ ≤
      (∑ m ∈ s, B m)+(∑ m ∈ s, C m) :=
  norm_sum_le_of_oriented_rows s K F B C hB hC

end GoldbachCircleToolkit.Examples.SortedPairSum
