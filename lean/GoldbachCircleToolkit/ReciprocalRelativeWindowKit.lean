import Mathlib

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.ReciprocalRelativeWindow

/-- Clip a relative-width integer window to a positive finite interval. -/
def window (N K D c : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun j => K < j ∧ c ≤ j ∧ j ≤ c + c / D)

/-- The reciprocal cost is bounded by the relative width plus one lattice endpoint. -/
theorem sum_inv_window_le (N K D c : ℕ) (hK : 0 < K) (hD : 0 < D) :
    (∑ j ∈ window N K D c, 1 / (j : ℝ)) ≤ 1 / (D : ℝ) + 1 / (K : ℝ) := by
  let b := max K c
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (hK.trans_le (le_max_left _ _))
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsub : window N K D c ⊆ Icc c (c + c / D) := by
    intro j hj
    exact mem_Icc.mpr (mem_filter.mp hj).2.2
  have hcard : ((window N K D c).card : ℝ) ≤ (c : ℝ) / D + 1 := by
    have hn : (window N K D c).card ≤ c / D + 1 := by
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using hc
    have hd : ((c / D : ℕ) : ℝ) ≤ (c : ℝ) / D := by
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast Nat.div_mul_le_self c D
    exact (Nat.cast_le.mpr hn).trans (by simp only [Nat.cast_add, Nat.cast_one]; linarith)
  calc
    _ ≤ ∑ _j ∈ window N K D c, 1 / (b : ℝ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hKj, hcj, _⟩ := (mem_filter.mp hj).2
      exact one_div_le_one_div_of_le hb (Nat.cast_le.mpr (max_le hKj.le hcj))
    _ = ((window N K D c).card : ℝ) * (1 / (b : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((c : ℝ) / D + 1) * (1 / (b : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((c : ℝ) / b) * (1 / (D : ℝ)) + 1 / (b : ℝ) := by ring
    _ ≤ _ := by
      have hc : (c : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb).mpr (Nat.cast_le.mpr (le_max_right _ _))
      have h₁ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 / (D : ℝ))
      have h₂ : 1 / (b : ℝ) ≤ 1 / (K : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hK) (Nat.cast_le.mpr (le_max_left K c))
      simpa only [one_mul] using add_le_add h₁ h₂

/-- A joint mask can vary with both coordinates and use a different window for
each row. Only containment in the window is needed. -/
theorem sum_inv_pair_le (N K D : ℕ) (c : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P]
    (hK : 0 < K) (hD : 0 < D)
    (hP : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, P i j → K < j ∧ c i ≤ j ∧ j ≤ c i + c i / D) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if P i j then 1 / ((i : ℝ) * j) else 0) ≤
      (∑ i ∈ Icc 1 N, 1 / (i : ℝ)) * (1 / (D : ℝ) + 1 / (K : ℝ)) := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter]
  simp_rw [← one_div_mul_one_div]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (sum_inv_window_le N K D (c i) hK hD)
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hP i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩
  · intros
    positivity

end GoldbachCircleToolkit.ReciprocalRelativeWindow
