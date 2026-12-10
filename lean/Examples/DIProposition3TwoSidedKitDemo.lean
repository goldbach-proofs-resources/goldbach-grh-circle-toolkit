import GoldbachCircleToolkit.DIProposition3TwoSidedKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3TwoSided
open scoped BigOperators

/-- Worked example for `sum_erase_eq_sum_ite`: erasing `x` from `s` is the same
as summing over `s` with the `y = x` term replaced by `0`. -/
theorem sum_erase_eq_sum_ite_demo (s : Finset ℕ) (F : ℕ → ℕ → ℝ) {x : ℕ} (hx : x ∈ s) :
    ∑ y ∈ s.erase x, F x y = ∑ y ∈ s, (if y = x then (0 : ℝ) else F x y) :=
  sum_erase_eq_sum_ite s F hx

/-- Worked example for `sum_offDiag_eq_two_mul_lt`: for a symmetric `F`, the
off-diagonal double sum is twice the sum over increasing pairs. -/
theorem sum_offDiag_eq_two_mul_lt_demo (s : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ x y, F x y = F y x) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, F x y =
      2 * ∑ x ∈ s, ∑ y ∈ s.filter (fun y ↦ x < y), F x y :=
  sum_offDiag_eq_two_mul_lt s F hF

/-- Worked example for `sum_lt_eq_sum_shift`: if any two elements of `s` differ
by at most `D`, the increasing pairs are reindexed by their difference `r`,
running over `Finset.Icc 1 D`. -/
theorem sum_lt_eq_sum_shift_demo (s : Finset ℕ) (F : ℕ → ℕ → ℝ) {D : ℕ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D) :
    ∑ x ∈ s, ∑ y ∈ s.filter (fun y ↦ x < y), F x y =
      ∑ r ∈ Finset.Icc 1 D, ∑ m ∈ s.filter (fun m ↦ m + r ∈ s), F m (m + r) :=
  sum_lt_eq_sum_shift s F hD

/-- Worked example for `two_sided_row_sum_le`: the two-sided row sum with a
nonnegative weight `w` is at most `2 · W · ∑ n ∈ s, ‖b n‖ ^ 2`, where `W`
bounds the weight sum over `Finset.Icc 1 D` and `D` bounds the diameter of `s`. -/
theorem two_sided_row_sum_le_demo (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {D : ℕ} {W : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D)
    (hW : ∑ r ∈ Finset.Icc 1 D, w r ≤ W) :
    ∑ m₁ ∈ s, ∑ m₂ ∈ s.erase m₁, ‖b m₁‖ * ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      2 * W * ∑ n ∈ s, ‖b n‖ ^ 2 :=
  two_sided_row_sum_le s b w hw hD hW

/-- Worked example for `two_sided_gcd_row_sum_le`: the same two-sided bound for
the gcd weight `w r = gcd(r, c) / r`, with `W` bounding the harmonic gcd sum. -/
theorem two_sided_gcd_row_sum_le_demo (s : Finset ℕ) (b : ℕ → ℂ) {c D : ℕ} {W : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D)
    (hW : ∑ r ∈ Finset.Icc 1 D, (Nat.gcd r c : ℝ) / (r : ℝ) ≤ W) :
    ∑ m₁ ∈ s, ∑ m₂ ∈ s.erase m₁, ‖b m₁‖ * ‖b m₂‖ *
        ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
          (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
      2 * W * ∑ n ∈ s, ‖b n‖ ^ 2 :=
  two_sided_gcd_row_sum_le s b hD hW

end GoldbachCircleToolkitExamples
