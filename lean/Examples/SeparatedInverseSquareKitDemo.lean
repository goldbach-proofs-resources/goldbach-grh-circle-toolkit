/-
Worked examples for `GoldbachCircleToolkit.SeparatedInverseSquareKit` on concrete separated sets
with `δ = 1`: the ordered points `1, 2, 3, 4`, the positive set `{10, 11}`, the two-sided set
`{-1, 1}`, and the weighted and elementary-constant variants on the same sets.
-/
import GoldbachCircleToolkit.SeparatedInverseSquareKit

namespace GoldbachCircleToolkit.SeparatedInverseSquareDemo

/-- Membership in the demo set `{10, 11}`. -/
theorem mem_pair_ten_eleven (x : ℝ) (hx : x ∈ ({10, 11} : Finset ℝ)) : x = 10 ∨ x = 11 := by
  simpa using hx

/-- Membership in the demo set `{-1, 1}`. -/
theorem mem_pair_minus_one_one (x : ℝ) (hx : x ∈ ({-1, 1} : Finset ℝ)) : x = -1 ∨ x = 1 := by
  simpa using hx

/-- The ordered points `1, 2, 3, 4` with `δ = 1`: the kit bounds `∑_{i < 4} 1 / (i + 1)²` by
`π² / 6`, and the sum itself is `205 / 144`. -/
theorem separatedInverseSquareOrderedDemo :
    (∑ i : Fin 4, 1 / (((i : ℕ) : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 ∧
      (1 : ℝ) + 1 / 4 + 1 / 9 + 1 / 16 = ∑ i : Fin 4, 1 / (((i : ℕ) : ℝ) + 1) ^ 2 := by
  have hfirst : ∀ i : Fin 4, (1 : ℝ) ≤ ((i : ℕ) : ℝ) + 1 := by
    intro i
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hgap : ∀ i j : Fin 4, i < j → (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 - (((i : ℕ) : ℝ) + 1) := by
    intro i j hij
    have h1 : (i : ℕ) + 1 ≤ (j : ℕ) := Nat.lt_iff_add_one_le.mp (Fin.lt_def.mp hij)
    have h2 : (((i : ℕ) : ℝ)) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨?_, ?_⟩
  · have h := GoldbachCircleToolkit.SeparatedInverseSquare.ordered_separated_inverse_squares
      (fun i : Fin 4 => ((i : ℕ) : ℝ) + 1) 1 (by norm_num) hfirst hgap
    simpa only [one_pow, mul_one] using h
  · norm_num [Fin.sum_univ_four]

/-- The bound on `1, 2, 3, 4` holds with room to spare: `205 / 144 ≤ 3 / 2 ≤ π² / 6`. -/
theorem separatedInverseSquareNumericDemo : (1 : ℝ) + 1 / 4 + 1 / 9 + 1 / 16 ≤ Real.pi ^ 2 / 6 := by
  have h1 : (1 : ℝ) + 1 / 4 + 1 / 9 + 1 / 16 = (205 : ℝ) / 144 := by norm_num
  have h2 : (205 : ℝ) / 144 ≤ (3 : ℝ) / 2 := by norm_num
  have h3 : (3 : ℝ) / 2 ≤ Real.pi ^ 2 / 6 := by
    have h9 : (3 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
    norm_num at h9
    linarith
  linarith

/-- The positive set `{10, 11}` with `δ = 1` is separated, so `1 / 100 + 1 / 121 ≤ π² / 6`. -/
theorem separatedInverseSquarePositiveSetDemo :
    (∑ x ∈ ({10, 11} : Finset ℝ), 1 / x ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have h := GoldbachCircleToolkit.SeparatedInverseSquare.positive_set_inverse_squares
    ({10, 11} : Finset ℝ) 1 (by norm_num)
    (by
      intro x hx
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;> norm_num)
    (by
      intro x hx y hy hxy
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;>
        rcases mem_pair_ten_eleven y hy with rfl | rfl <;>
        first
          | exact absurd rfl hxy
          | norm_num)
  simpa only [one_pow, mul_one, div_one] using h

/-- The two-sided set `{-1, 1}` with `δ = 1` avoids `(-1, 1)` and is separated, so
`2 = 1 / 1 + 1 / 1 ≤ π² / 3`. -/
theorem separatedInverseSquareTwoSidedDemo :
    (∑ x ∈ ({-1, 1} : Finset ℝ), 1 / x ^ 2) ≤ Real.pi ^ 2 / 3 := by
  have h := GoldbachCircleToolkit.SeparatedInverseSquare.separated_set_inverse_squares
    ({-1, 1} : Finset ℝ) 1 (by norm_num)
    (by
      intro x hx
      rcases mem_pair_minus_one_one x hx with rfl | rfl <;> norm_num)
    (by
      intro x hx y hy hxy
      rcases mem_pair_minus_one_one x hx with rfl | rfl <;>
        rcases mem_pair_minus_one_one y hy with rfl | rfl <;>
        first
          | exact absurd rfl hxy
          | norm_num)
  simpa only [one_pow, mul_one, div_one] using h

/-- Weighted version on `{10, 11}` with the weight `w x = 1 / x`, which lies in `[0, 1]` there:
`∑ (1 / x) / x² ≤ π² / 6`. -/
theorem separatedInverseSquareWeightedDemo :
    (∑ x ∈ ({10, 11} : Finset ℝ), (1 / x) / x ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have h := GoldbachCircleToolkit.SeparatedInverseSquare.positive_set_inverse_squares_weighted
    ({10, 11} : Finset ℝ) 1 (fun x => 1 / x) (by norm_num)
    (by
      intro x hx
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;> norm_num)
    (by
      intro x hx y hy hxy
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;>
        rcases mem_pair_ten_eleven y hy with rfl | rfl <;>
        first
          | exact absurd rfl hxy
          | norm_num)
    (by
      intro x hx
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      rcases mem_pair_ten_eleven x hx with rfl | rfl <;> norm_num)
  simpa only [one_pow, mul_one, div_one] using h

/-- Elementary constant on `{-1, 1}`: `separated_set_inverse_squares_le_four` gives
`2 ≤ 4` without any value of `π`. -/
theorem separatedInverseSquareElementaryDemo :
    (∑ x ∈ ({-1, 1} : Finset ℝ), 1 / x ^ 2) ≤ 4 := by
  have h := GoldbachCircleToolkit.SeparatedInverseSquare.separated_set_inverse_squares_le_four
    ({-1, 1} : Finset ℝ) 1 (by norm_num)
    (by
      intro x hx
      rcases mem_pair_minus_one_one x hx with rfl | rfl <;> norm_num)
    (by
      intro x hx y hy hxy
      rcases mem_pair_minus_one_one x hx with rfl | rfl <;>
        rcases mem_pair_minus_one_one y hy with rfl | rfl <;>
        first
          | exact absurd rfl hxy
          | norm_num)
  simpa only [one_pow, mul_one, div_one] using h

end GoldbachCircleToolkit.SeparatedInverseSquareDemo
