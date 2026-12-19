import GoldbachCircleToolkit.RadicalPrefixKit

/-!
End-to-end demo for `RadicalPrefixKit`: both public bounds are applied to the concrete
prime set `A = {5, 7, 11, 13, 17, 19, 23}` (whose reciprocal-deficiency product is at most
`1/2` while deleting `23` crosses above `1/2`), and the numerical values of the statements
are checked by `norm_num`.
-/

namespace GoldbachCircleToolkitExamples.RadicalPrefix

open GoldbachCircleToolkit.RadicalPrefixKit

/-- The five-start bound at `A = {5, 7, 11, 13, 17, 19, 23}`: the prime product is at most
`(8/5)^(2^7) - (8/5)^(2^6)`. -/
example : (∏ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (p : ℚ))
    ≤ (8 / 5 : ℚ) ^ (2 ^ 7) - (8 / 5 : ℚ) ^ (2 ^ 6) :=
  radical_prefix_bound_five ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
    (by decide) (by decide) (by decide) (by norm_num)
    (by
      have hmax : ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ).max' (by decide) = 23 := by decide
      rw [hmax]
      rw [show ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 23 = {5, 7, 11, 13, 17, 19} by
        decide]
      norm_num)

/-- The rough bound at the same set: since `5 ∈ A` it takes the `8/5` branch and gives the
same numerical bound. -/
example : (∏ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (p : ℚ))
    ≤ (8 / 5 : ℚ) ^ (2 ^ 7) - (8 / 5 : ℚ) ^ (2 ^ 6) :=
  radical_prefix_bound_rough ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
    (by decide) (by decide) (by norm_num)
    (by
      have hmax : ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ).max' (by decide) = 23 := by decide
      rw [hmax]
      rw [show ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 23 = {5, 7, 11, 13, 17, 19} by
        decide]
      norm_num)

/-- Numeric checks: the prime product over `A = {5}` is `5`, and the two `|A| = 2`
constants are `2496/625` for the base `8/5` and `45/16` for the base `3/2`. -/
theorem constants : (∏ p ∈ ({5} : Finset ℕ), (p : ℚ)) = 5 ∧
    (8 / 5 : ℚ) ^ (2 ^ 2) - (8 / 5 : ℚ) ^ (2 ^ 1) = 2496 / 625 ∧
    (3 / 2 : ℚ) ^ (2 ^ 2) - (3 / 2 : ℚ) ^ (2 ^ 1) = 45 / 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end GoldbachCircleToolkitExamples.RadicalPrefix
