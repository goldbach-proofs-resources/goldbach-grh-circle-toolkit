import GoldbachCircleToolkit.ReciprocalRelativeWindowKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.ReciprocalRelativeWindow

namespace GoldbachCircleToolkit.ReciprocalRelativeWindowDemo

theorem clipped_window : window 10 5 2 4 = {6} := by decide

theorem empty_window : window 8 1 2 10 = ∅ := by decide

-- A varying endpoint near the ratio 3/2, intersected with a common-period cutoff.
theorem ratio_three_halves (N K D R : ℕ) (hK : 0 < K) (hD : 0 < D) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      if (K < j ∧ 3 * i / 2 ≤ j ∧ j ≤ 3 * i / 2 + (3 * i / 2) / D) ∧
        i.lcm j ≤ R then 1 / ((i : ℝ) * j) else 0) ≤
      (∑ i ∈ Icc 1 N, 1 / (i : ℝ)) * (1 / (D : ℝ) + 1 / (K : ℝ)) :=
  sum_inv_pair_le N K D (fun i => 3 * i / 2)
    (fun i j => (K < j ∧ 3 * i / 2 ≤ j ∧ j ≤ 3 * i / 2 + (3 * i / 2) / D) ∧ i.lcm j ≤ R)
    hK hD (fun _ _ _ _ hj => hj.1)

end GoldbachCircleToolkit.ReciprocalRelativeWindowDemo
