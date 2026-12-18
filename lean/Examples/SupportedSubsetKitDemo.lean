import GoldbachCircleToolkit.SupportedSubsetKit

/-!
# Choosing vertices using thresholded incidence counts
-/

open Finset GoldbachCircleToolkit.SupportedSums

namespace GoldbachCircleToolkit.SupportedSubsetDemo

variable {α ι : Type*} [DecidableEq α]

/-- For each set in a family, only the number of selected points
above its individual threshold contributes to the score. -/
theorem incidences (I : Finset ι) (F : ι → Finset α) (a : ι → ℝ)
    (ap : ∀ i, 0 ≤ a i) (A : Finset α) (k : ℝ) (kp : 0 ≤ k) :
    let n (W : Finset α) (i : ι) := ((W ∩ F i).card:ℝ)
    let g (W : Finset α) := ∑ i ∈ I, max 0 (n W i - a i)
    ∃ W ⊆ A, g A - k*A.card ≤ g W - k*W.card + Real.sqrt (2*(k*A.card)*∑ i ∈ I,a i) ∧
      ∀ B ⊂ W, k*((W.card:ℝ)-B.card) <
        ∑ i ∈ I, max 0 (n W i - a i) / n W i * (n W i - n B i) := by
  classical
  intro n g
  let S : GoldbachCircleToolkit.SupportedSums.System α Unit ι := {
    rows := fun _ => I
    weight := fun _ _ => 1
    floorValue := fun _ => a
    size := fun W _ => n W
    fee := fun _ _ => 0
    weight_nonneg := fun _ _ => zero_le_one
    floor_nonneg := fun _ => ap
    size_nonneg := fun _ _ _ => Nat.cast_nonneg _
    size_mono := fun h _ _ => Nat.cast_le.mpr (card_le_card (inter_subset_inter_right h))
    fee_mono := fun _ _ => le_rfl }
  have value (W : Finset α) : S.value W () = g W := by
    simp [S,System.value,g,excess]
  have nn (W : Finset α) : 0 ≤ g W := sum_nonneg fun _ _ => le_max_left ..
  have gain (W : Finset α) : S.gain {()} W = g W := by
    rw [System.gain,sum_singleton,value]
    exact (show max 0 (g W-0) = g W by rw [sub_zero,max_eq_right (nn W)])
  obtain ⟨W,sub,ok,h⟩ := S.supported_subset {()} A (fun V => k*V.card)
    (fun _ _ => mul_nonneg kp (Nat.cast_nonneg _))
  rw [gain,gain] at h
  refine ⟨W,sub,by simpa [S,System.amount] using h,?_⟩
  intro B small
  rw [mul_sub]
  apply (ok B small).trans_le
  have all : S.openGroups {()} W ⊆ {()} := filter_subset ..
  have total := sum_le_sum_of_subset_of_nonneg all
    (f := S.marginal W B) (fun t _ _ => S.marginal_nonneg small.subset t)
  rw [sum_singleton] at total
  simpa [System.paid,S,System.marginal,excess] using total

end GoldbachCircleToolkit.SupportedSubsetDemo
