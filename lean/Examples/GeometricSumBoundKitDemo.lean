import GoldbachCircleToolkit.GeometricSumBoundKit

/-!
# End-to-end demo for `GeometricSumBoundKit`

The kit is used at the half period `x = 1 / 2`, where the phase is `-1` and every bound can be
compared with the exact value of the sum.

* The geometric sum of `-1` is bounded by its length (`norm_geometric_sum_le_card`) and by `1`
  (`norm_geometric_sum_le_two_div`, `norm_geometric_phase_sum_le`); over five terms the sum is
  exactly `1`, so the last two bounds are attained.
* The alternating sequence has period `2` and sum zero over a period;
  `periodic_sum_norm_le` bounds its initial-segment sums by `2`.
-/

namespace GoldbachCircleToolkit.GeometricSumBoundDemo

open Finset GoldbachCircleToolkit.GeometricSumBound

/-- The phase at the half period is `-1`: the exponent is `π i`. -/
theorem expPhaseDemo_half :
    Complex.exp (Complex.I * (2 * Real.pi * (1 / 2 : ℝ) : ℝ)) = -1 := by
  have harg : (2 * Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi := by ring
  rw [harg, mul_comm]
  exact Complex.exp_pi_mul_I

/-- The length bound at `z = -1`. -/
theorem normGeometricSumLeCardDemo (N : ℕ) : ‖∑ j ∈ Finset.range N, (-1 : ℂ) ^ j‖ ≤ (N : ℝ) :=
  norm_geometric_sum_le_card (by norm_num) N

/-- At `z = -1` the bound `2 / ‖z - 1‖` is `1`. -/
theorem normGeometricSumLeTwoDivDemo (N : ℕ) : ‖∑ j ∈ Finset.range N, (-1 : ℂ) ^ j‖ ≤ 1 := by
  have h := norm_geometric_sum_le_two_div (z := -1) (by norm_num) (by norm_num) N
  rw [show (2 : ℝ) / ‖(-1 : ℂ) - 1‖ = 1 by norm_num] at h
  exact h

/-- At `x = 1 / 2` the bound `1 / |sin πx|` is `1`. -/
theorem normGeometricPhaseSumDemo (N : ℕ) :
    ‖∑ j ∈ Finset.range N,
      (Complex.exp (Complex.I * (2 * Real.pi * (1 / 2 : ℝ) : ℝ))) ^ j‖ ≤ 1 := by
  have hsin : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h := norm_geometric_phase_sum_le (x := 1 / 2)
    (by rw [hsin, Real.sin_pi_div_two]; norm_num) N
  rw [hsin, Real.sin_pi_div_two, abs_one, one_div_one] at h
  exact h

/-- The alternating sequence as a periodic sequence: period `2`, zero sum over a period, terms of
norm `1`, so the initial-segment sums have norm at most `2`. -/
theorem periodicSumNormDemo_alternating (N : ℕ) :
    ‖∑ n ∈ Finset.range N, (-1 : ℂ) ^ n‖ ≤ (2 : ℝ) :=
  periodic_sum_norm_le (q := 2) (by norm_num) (f := fun n => (-1 : ℂ) ^ n)
    (by intro n; simp [pow_add]) (by simp [Finset.sum_range_succ]) (by intro n; simp) N

/-- End to end at the half period: the geometric sum of the phase over five terms is bounded by
`1 / |sin (π / 2)| = 1` through `norm_geometric_phase_sum_le`, and its exact value is `1`, so the
bound is attained. -/
theorem geometricSumBoundDemo :
    ‖∑ j ∈ Finset.range 5,
      (Complex.exp (Complex.I * (2 * Real.pi * (1 / 2 : ℝ) : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * (1 / 2 : ℝ))| ∧
    ‖∑ j ∈ Finset.range 5,
      (Complex.exp (Complex.I * (2 * Real.pi * (1 / 2 : ℝ) : ℝ))) ^ j‖ = 1 := by
  have hbound := normGeometricPhaseSumDemo 5
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, abs_one,
    one_div_one]
  refine ⟨hbound, ?_⟩
  rw [expPhaseDemo_half]
  norm_num [Finset.sum_range_succ]

end GoldbachCircleToolkit.GeometricSumBoundDemo
