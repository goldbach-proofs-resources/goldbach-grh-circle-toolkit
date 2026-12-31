import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite product weights for retaining or deleting groups of coordinates. -/

namespace GoldbachCircleToolkit.PowersetWeightProjection
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- The product weight of a selected set inside a finite ambient set. -/
noncomputable def weight (H A : Finset ι) (g : ι → ℝ) : ℝ :=
  ∏ i ∈ H, if i ∈ A then g i else 1 - g i

/-- The weighted sum over all selections from the finite ambient set. -/
noncomputable def weightSum (H : Finset ι) (g : ι → ℝ) (P : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ H.powerset, weight H A g * P A

/-- Bounding the contribution with no deleted coordinate selected needs no strict positivity. -/
theorem deleted_mass_mul_weightSum_le (H E : Finset ι) (hE : E ⊆ H)
    {g : ι → ℝ} (hg₀ : ∀ i ∈ H, 0 ≤ g i) (hg₁ : ∀ i ∈ H, g i ≤ 1)
    {P : Finset ι → ℝ} (hP : ∀ A ⊆ H, 0 ≤ P A) :
    (∏ i ∈ E, (1 - g i)) * weightSum (H \ E) g P ≤ weightSum H g P := by
  have hs : (H \ E).powerset ⊆ H.powerset := by
    intro A hA
    exact mem_powerset.mpr ((mem_powerset.mp hA).trans sdiff_subset)
  have hw (A : Finset ι) (hA : A ∈ (H \ E).powerset) :
      weight H A g = (∏ i ∈ E, (1 - g i)) * weight (H \ E) A g := by
    have heq : (H \ E) ∪ E = H := sdiff_union_of_subset hE
    unfold weight
    conv_lhs => rw [← heq, prod_union sdiff_disjoint, mul_comm]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hni : i ∉ A := fun hia => (mem_sdiff.mp (mem_powerset.mp hA hia)).2 hi
    simp [hni]
  unfold weightSum
  rw [mul_sum]
  calc
    _ = ∑ A ∈ (H \ E).powerset, weight H A g * P A := by
      apply sum_congr rfl
      intro A hA
      rw [hw A hA, mul_assoc]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro A hA _
      apply mul_nonneg _ (hP A (mem_powerset.mp hA))
      unfold weight
      apply prod_nonneg
      intro i hi
      split_ifs
      · exact hg₀ i hi
      · exact sub_nonneg.mpr (hg₁ i hi)

/-- The conditional bound in division form when each deleted coordinate can be absent. -/
theorem weightSum_delete_le_div (H E : Finset ι) (hE : E ⊆ H)
    {g : ι → ℝ} (hg₀ : ∀ i ∈ H, 0 ≤ g i) (hg₁ : ∀ i ∈ H, g i ≤ 1)
    (hE₁ : ∀ i ∈ E, g i < 1) {P : Finset ι → ℝ} (hP : ∀ A ⊆ H, 0 ≤ P A) :
    weightSum (H \ E) g P ≤ weightSum H g P / ∏ i ∈ E, (1 - g i) := by
  have hpos : 0 < ∏ i ∈ E, (1 - g i) :=
    prod_pos (fun i hi => sub_pos.mpr (hE₁ i hi))
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  exact deleted_mass_mul_weightSum_le H E hE hg₀ hg₁ hP

end GoldbachCircleToolkit.PowersetWeightProjection
