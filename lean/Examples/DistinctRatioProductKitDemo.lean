import GoldbachCircleToolkit.DistinctRatioProductKit

/-!
End-to-end demo for `DistinctRatioProductKit`: the numerical value of the product on
`{2, 3, 5}` together with the `S.card + 1` bound, the trivial singleton case, sharpness of
the constant on the initial segment `{2, 3, 4}`, and the general lower-bound form with
`m = 3` on `{3, 4, 5}`.

The concrete products are discharged by `Finset.prod_insert` / `Finset.prod_singleton`
plus `norm_num`; the cardinalities by `decide`.
-/

namespace GoldbachCircleToolkitExamples.DistinctRatioProduct

open Finset GoldbachCircleToolkit.DistinctRatioProduct

/-- For `S = {2, 3, 5}` the product is `15 / 4`, below `S.card + 1 = 4`. -/
theorem distinctRatioProductDemo :
    (∏ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) = 15 / 4 ∧
      (∏ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) ≤ 4 := by
  have hval : (∏ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) = 15 / 4 := by
    rw [Finset.prod_insert (show (2 : ℕ) ∉ ({3, 5} : Finset ℕ) by decide),
        Finset.prod_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide),
        Finset.prod_singleton]
    norm_num
  refine ⟨hval, ?_⟩
  have h := prod_div_sub_one_le_card_add_one ({2, 3, 5} : Finset ℕ) (by
    simp [Finset.mem_insert, Finset.mem_singleton])
  have hc : (({2, 3, 5} : Finset ℕ).card : ℝ) + 1 = 4 := by
    rw [show ({2, 3, 5} : Finset ℕ).card = 3 by decide]
    norm_num
  linarith

/-- A singleton is the trivial case: `7 / 6 ≤ 2`. -/
theorem distinctRatioProductSingletonDemo :
    (∏ p ∈ ({7} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) = 7 / 6 ∧
      (∏ p ∈ ({7} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
  have hval : (∏ p ∈ ({7} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) = 7 / 6 := by
    rw [Finset.prod_singleton]
    norm_num
  refine ⟨hval, ?_⟩
  have h := prod_div_sub_one_le_card_add_one ({7} : Finset ℕ) (by
    simp [Finset.mem_singleton])
  have hc : (({7} : Finset ℕ).card : ℝ) + 1 = 2 := by
    rw [show ({7} : Finset ℕ).card = 1 by decide]
    norm_num
  linarith

/-- The bound is sharp: the initial segment `{2, 3, 4}` attains equality with `S.card + 1`. -/
theorem distinctRatioProductWorstCaseDemo :
    (∏ p ∈ ({2, 3, 4} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) =
      (({2, 3, 4} : Finset ℕ).card : ℝ) + 1 := by
  rw [Finset.prod_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
      Finset.prod_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide),
      Finset.prod_singleton,
      show ({2, 3, 4} : Finset ℕ).card = 3 by decide]
  norm_num

/-- A lower bound other than `2`: for `S = {3, 4, 5}` the general form reads `5 / 2 ≤ 5 / 2`. -/
theorem distinctRatioProductStrongFormDemo :
    (∏ p ∈ ({3, 4, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) ≤ 5 / 2 := by
  have h := prod_div_sub_one_le 3 (by norm_num) ({3, 4, 5} : Finset ℕ) (by
    simp [Finset.mem_insert, Finset.mem_singleton])
  have hc : (((3 : ℕ) : ℝ) + (({3, 4, 5} : Finset ℕ).card : ℝ) - 1) /
      (((3 : ℕ) : ℝ) - 1) = 5 / 2 := by
    rw [show ({3, 4, 5} : Finset ℕ).card = 3 by decide]
    norm_num
  linarith

end GoldbachCircleToolkitExamples.DistinctRatioProduct
