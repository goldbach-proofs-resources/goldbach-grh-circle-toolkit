import GoldbachCircleToolkit.DIProposition3AssemblyKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3Assembly
open scoped BigOperators

/-- Worked example for `shifted_energy_row_sum_le`: if every shifted row
`S r` (`r ∈ R`) lands in a common block `T`, then the weighted sum of the shifted
energies is at most the weight sum times the energy of `T`. -/
theorem shifted_energy_row_sum_demo (S : ℕ → Finset ℕ) (R T : Finset ℕ)
    (b : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hT : ∀ r ∈ R, ∀ m ∈ S r, m + r ∈ T) :
    ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b (m + r)‖ ^ 2) ≤
      (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) :=
  shifted_energy_row_sum_le S R T b w hw hT

/-- Worked example for `shifted_product_row_sum_le`: the same conclusion for the
cross terms `‖b m‖ · ‖b (m + r)‖`, under the extra hypothesis that each `S r`
already lies in `T`. -/
theorem shifted_product_row_sum_demo (S : ℕ → Finset ℕ) (R T : Finset ℕ)
    (b : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hsT : ∀ r ∈ R, ∀ m ∈ S r, m ∈ T)
    (hT : ∀ r ∈ R, ∀ m ∈ S r, m + r ∈ T) :
    ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖) ≤
      (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) :=
  shifted_product_row_sum_le S R T b w hw hsT hT

/-- Worked example for `shifted_product_row_sum_le_of_weight_sum`: with
`S r = {m ∈ s | m + r ∈ s}` and `T = s`, a bound `W` on the weight sum
`∑ r ∈ R, w r` gives the bound `W · ∑ n ∈ s, ‖b n‖ ^ 2`. -/
theorem shifted_product_row_sum_of_weight_sum_demo (s R : Finset ℕ) (b : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) {W : ℝ}
    (hW : ∑ r ∈ R, w r ≤ W) :
    ∑ r ∈ R, w r * (∑ m ∈ s.filter (fun m ↦ m + r ∈ s), ‖b m‖ * ‖b (m + r)‖) ≤
      W * (∑ n ∈ s, ‖b n‖ ^ 2) :=
  shifted_product_row_sum_le_of_weight_sum s R b w hw hW

end GoldbachCircleToolkitExamples
