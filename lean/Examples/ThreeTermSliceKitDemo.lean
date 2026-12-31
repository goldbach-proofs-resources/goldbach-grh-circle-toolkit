import GoldbachCircleToolkit.ThreeTermSliceKit

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.ThreeTermSlice.Examples

/-- In a nonempty family of pairwise coprime divisors, some divisor has mean
square discrepancy at most twelve divided by the number of divisors. -/
theorem smallSliceDemo {I : Type*} [Fintype I] [Nonempty I]
    {M : ℕ} [NeZero M] (q : I → ℕ) [∀ i, NeZero (q i)]
    (hd : ∀ i, q i ∣ M) (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (f g u : ZMod M → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    ∃ i, (𝔼 r, (slice (residues q hd i) f g u r - average f g u) ^ 2) ≤
      12 / (Fintype.card I : ℝ) := by
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ h i)
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard] at hsum
  exact (cyclic_slice_variance_le q hd hc f g u hf hg hu).not_gt hsum

end GoldbachCircleToolkit.ThreeTermSlice.Examples
