import GoldbachCircleToolkit.AbelSummationKit

/-!
# Worked examples for `GoldbachCircleToolkit.AbelSummationKit`

The identity of `abel_discrete_Icc` is checked at a small interval over the integers, where
both sides can be evaluated, and then used as a rewrite.  Abel's inequality, the variation
bound and the block estimate are read where the hypotheses on the sums over the initial
segments are counts.
-/

open Finset

namespace GoldbachCircleToolkit.AbelSummationDemo

open GoldbachCircleToolkit.AbelSummation

/-- The identity of `abel_discrete_Icc` on `Icc 2 5` for `bseq = id` and `f k = k ^ 2`, both
sides evaluated: `2 * 4 + 3 * 9 + 4 * 16 + 5 * 25 = 224` and
`14 * 25 - (2 * 5 + 5 * 7 + 9 * 9) = 224`. -/
theorem abelDiscreteIccDemo :
    (∑ k ∈ Finset.Icc 2 5, ((k : ℕ) : ℤ) * (((k : ℕ) : ℤ)) ^ 2) =
      (∑ i ∈ Finset.Icc 2 5, ((i : ℕ) : ℤ)) * (25 : ℤ) -
        ∑ k ∈ Finset.Ico 2 5, (∑ i ∈ Finset.Icc 2 k, ((i : ℕ) : ℤ)) *
          ((((k + 1 : ℕ) : ℤ)) ^ 2 - ((k : ℕ) : ℤ) ^ 2) := by
  decide

/-- The same instance used as a rewrite: the right-hand side of `abel_discrete_Icc` is replaced
by the left-hand side, which evaluates to `224`. -/
theorem abelDiscreteIccRewriteDemo :
    (∑ i ∈ Finset.Icc 2 5, ((i : ℕ) : ℤ)) * (((5 : ℕ) : ℤ)) ^ 2 -
      ∑ k ∈ Finset.Ico 2 5, (∑ i ∈ Finset.Icc 2 k, ((i : ℕ) : ℤ)) *
        ((((k + 1 : ℕ) : ℤ)) ^ 2 - ((k : ℕ) : ℤ) ^ 2) = (224 : ℤ) := by
  rw [← abel_discrete_Icc (fun k => ((k : ℕ) : ℤ)) (fun k => (((k : ℕ) : ℤ)) ^ 2)
    (by norm_num : (2 : ℕ) ≤ 5)]
  decide

/-- Abel's inequality `abel_bound_Icc` for the constant sequences `1` on `Icc 0 5`: the sums
over `Icc 0 i` have `i + 1` terms, so `B = 6`, and the bound reads `6 ≤ 6`. -/
theorem abelBoundIccDemo :
    ‖∑ _n ∈ Finset.Icc (0 : ℕ) 5, (1 : ℂ) * ((1 : ℝ) : ℂ)‖ ≤ (6 : ℝ) := by
  refine abel_bound_Icc (fun _ => 1) (fun _ => (1 : ℝ)) 0 5 6 (by norm_num) (fun _ _ => by norm_num)
    (by norm_num) (fun _ _ => by norm_num) ?_
  intro i _ hi
  have hsum : (∑ _n ∈ Finset.Icc 0 i, (1 : ℂ)) = ((i + 1 : ℕ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.sub_zero]
  rw [hsum, Complex.norm_natCast]
  exact_mod_cast (by omega : (i : ℕ) + 1 ≤ 6)

/-- `abel_variation_bound_Ioc_smul` for the constant sequence `1` in `ℝ` and the weight `k` on
`Ioc 0 5`: the sums over `Ioc 0 y` are `y`, so `B = 5`, and the bound reads `15 ≤ 5 * (5 + 5)`. -/
theorem abelVariationBoundIocDemo :
    ‖∑ k ∈ Finset.Ioc (0 : ℕ) 5, (k : ℝ) • (1 : ℝ)‖ ≤
      (5 : ℝ) * (|(5 : ℝ)| + ∑ k ∈ Finset.Ico (0 : ℕ) 5, |((k + 1 : ℕ) : ℝ) - (k : ℝ)|) := by
  refine abel_variation_bound_Ioc_smul (fun _ => (1 : ℝ)) (fun k => (k : ℝ)) (by norm_num) ?_
  intro y _ hy
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.cast_sub (Nat.zero_le y),
    Real.norm_eq_abs]
  exact_mod_cast hy

/-- `sum_int_Ico_le_blocks` for the constant sequence `1`, blocks of length `3` and four blocks
from any `L`: the sum over `Ico L (L + 12)` is at most `4 * 3`. -/
theorem sumIntIcoLeBlocksDemo (L : ℤ) :
    (∑ _n ∈ Finset.Ico L (L + (12 : ℤ)), (1 : ℝ)) ≤ (4 : ℝ) * (3 : ℝ) := by
  have hblock : ∀ K : ℤ, ∑ _n ∈ Finset.Ico K (K + 3), (1 : ℝ) ≤ (3 : ℝ) := by
    intro K
    simp [Finset.sum_const, Int.card_Ico]
  have h := sum_int_Ico_le_blocks (fun _ => (1 : ℝ)) 3 (by norm_num) 3 hblock L 4
  convert h using 2
  norm_num

end GoldbachCircleToolkit.AbelSummationDemo
