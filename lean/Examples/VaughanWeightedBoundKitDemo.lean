/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for VaughanWeightedBoundKit on small concrete instances: the
summation-by-parts identity with both sides evaluated, the logarithmic weight bound for the
constant sequence, and the triangular tail on an interval with integer endpoints. -/
import GoldbachCircleToolkit.VaughanWeightedBoundKit

namespace GoldbachCircleToolkit.VaughanWeightedBoundDemo

open scoped BigOperators
open GoldbachCircleToolkit.VaughanWeightedBound

/-- The summation-by-parts identity on `j = 0, …, 4` with `a j = j` and `b j = j + 1`,
read off the kit. -/
theorem vaughanWeightedBoundDemo :
    (∑ j ∈ Finset.range 5, ((j + 1 : ℕ) : ℂ) * (((j + 1 : ℕ) : ℂ) - (j : ℂ))) =
      ((5 : ℕ) : ℂ) * ((5 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) * (0 : ℂ) -
        ∑ j ∈ Finset.range 4, (((j + 1 + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) * ((j + 1 : ℕ) : ℂ) :=
  weighted_difference_sum (fun j => (j : ℂ)) (fun j => ((j + 1 : ℕ) : ℂ)) 4

/-- The left side of `vaughanWeightedBoundDemo` is `15`. -/
theorem vaughanWeightedBoundDemo_left :
    (∑ j ∈ Finset.range 5, ((j + 1 : ℕ) : ℂ) * (((j + 1 : ℕ) : ℂ) - (j : ℂ))) = 15 := by
  norm_num [Finset.sum_range_succ]

/-- The right side of `vaughanWeightedBoundDemo` is `15` as well. -/
theorem vaughanWeightedBoundDemo_right :
    ((5 : ℕ) : ℂ) * ((5 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) * (0 : ℂ) -
        ∑ j ∈ Finset.range 4, (((j + 1 + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) * ((j + 1 : ℕ) : ℂ) =
      15 := by
  norm_num [Finset.sum_range_succ]

/-- The logarithmic weight bound for the constant sequence `1` on `1, …, 2`: every initial
sum has norm `k`, which is at most `2`, and the bound is `2 * 2 * log 2`. -/
theorem logWeightedDemo :
    ‖∑ j ∈ Finset.Ioc 0 2, ((Real.log (j : ℕ) : ℂ)) * (1 : ℂ)‖ ≤ 2 * (2 : ℝ) * Real.log 2 :=
  log_weighted_sum_norm_le (fun _ => (1 : ℂ)) 2 2 (by
    intro k hk
    simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_one, Complex.norm_natCast]
    exact_mod_cast hk)

/-- The left side of `logWeightedDemo` is `log 2`. -/
theorem logWeightedDemo_value :
    ∑ j ∈ Finset.Ioc 0 2, ((Real.log (j : ℕ) : ℂ)) * (1 : ℂ) = (Real.log 2 : ℂ) := by
  rw [Finset.sum_Ioc_succ_top (by norm_num), Finset.sum_Ioc_succ_top (by norm_num)]
  simp

/-- The triangular tail on `x = 2`, `h = 3`, `L = 1` with `a n = 1`: the interval is
`{3, 4, 5}` and the bound is `(3 + 1) * (3 * 1)`. -/
theorem triangularDemo :
    ‖∑ n ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊(2 : ℝ) + 3⌋₊,
      ((((2 : ℝ) + 3 - (n : ℝ)) : ℝ) : ℂ) * (1 : ℂ)‖ ≤
      ((3 : ℝ) + 1) * ((3 : ℝ) * (1 : ℝ)) :=
  weightedPrefix_tail_bound (x := 2) (h := 3) (L := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => 1) (by intro _ _; simp)

/-- The sum in `triangularDemo` is `2 + 1 + 0 = 3`. -/
theorem triangularDemo_value :
    (∑ n ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊(2 : ℝ) + 3⌋₊,
      ((((2 : ℝ) + 3 - (n : ℝ)) : ℝ) : ℂ) * (1 : ℂ)) = ((3 : ℝ) : ℂ) := by
  norm_num [Finset.sum_Ioc_succ_top]

/-- The bound in `triangularDemo` is `12`. -/
theorem triangularDemo_bound : ((3 : ℝ) + 1) * ((3 : ℝ) * (1 : ℝ)) = 12 := by
  norm_num

end GoldbachCircleToolkit.VaughanWeightedBoundDemo
