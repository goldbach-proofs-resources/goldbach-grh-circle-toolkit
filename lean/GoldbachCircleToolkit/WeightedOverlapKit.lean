import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A weight bound from bounded intersections of high columns

For a rational matrix with entries at most one, fix a rational threshold at most
one. If each two distinct rows are simultaneously above the threshold in at
most κ columns, their total weight admits the bound below.
The number of columns can be zero and the entries may be negative.
`sum_le_of_pair_overlap` proves the weight bound. For tables indexed by
quotients, `overlap_of_quotient_multiplicity` supplies its intersection
hypothesis. The family `twoRows` attains the bound in `twoRows_attains`.

Formalization by ywd05 with OpenAI GPT-6 in Codex. Apache-2.0.
-/

namespace GoldbachCircleToolkit.WeightedOverlapKit

/-- Each column outside the common high set costs a pair of rows at least
1 − α in combined weight. Sum over a cyclic shift of all rows. -/
theorem sum_le_of_pair_overlap {b c κ : ℕ} (hb : 2 ≤ b) (α : ℚ) (hα : α ≤ 1)
    (J : Fin b → Fin c → ℚ) (hweight : ∀ i j, J i j ≤ 1)
    (hover : ∀ i k, i ≠ k →
      (Finset.univ.filter (fun j => α < J i j ∧ α < J k j)).card ≤ κ) :
    (∑ i, ∑ j, J i j) ≤ (b : ℚ) * c - (b : ℚ) * (c - (κ : ℚ)) * (1 - α) / 2 := by
  classical
  have pair (i k : Fin b) (hne : i ≠ k) :
      (∑ j, J i j) + (∑ j, J k j) ≤ (c : ℚ) * (1 + α) + (1 - α) * κ := by
    let H (j : Fin c) := α < J i j ∧ α < J k j
    have per (j : Fin c) :
        J i j + J k j ≤ (1 + α) + (1 - α) * (if H j then (1 : ℚ) else 0) := by
      by_cases h : H j
      · simp only [ite_eq_left h, mul_one]
        linarith [hweight i j, hweight k j]
      · simp only [ite_eq_right h, mul_zero, add_zero]
        change ¬ (_ ∧ _) at h
        by_cases hi : α < J i j
        · have hk : J k j ≤ α := le_of_not_gt (fun hk => h ⟨hi, hk⟩)
          linarith [hweight i j]
        · linarith [hweight k j]
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin c))) (fun j _ => per j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole] at total
    have card : ((Finset.univ.filter H).card : ℚ) ≤ (κ : ℚ) := by exact_mod_cast hover i k hne
    linarith only [total, mul_le_mul_of_nonneg_left card (sub_nonneg.mpr hα)]
  let _ : NeZero b := ⟨by omega⟩
  let e : Fin b ≃ Fin b := Equiv.addRight 1
  have ne (i : Fin b) : i ≠ e i := by
    change i ≠ i + 1
    intro he
    have hz : (0 : Fin b) = 1 := add_left_cancel (show i + 0 = i + 1 by simpa using he)
    have hv := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)] at hv
  have totals := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b)))
    (fun i _ => pair i (e i) (ne i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at totals
  rw [e.sum_comp (fun i => ∑ j, J i j)] at totals
  linarith only [totals]

/-- Quotient multiplicity bounds common high columns for ratio-indexed matrices. -/
theorem overlap_of_quotient_multiplicity {b c κ : ℕ} (α : ℚ) (J : Fin b → Fin c → ℚ)
    (v : Fin b → ℚ) (w : Fin c → ℚ) (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ j, w j ≠ 0)
    (hvi : Function.Injective v) (hwi : Function.Injective w) (R : Finset ℚ)
    (hhigh : ∀ i j, α < J i j → v i / w j ∈ R)
    (hmult : ∀ z : ℚ, ((R.product R).filter (fun t => t.1 ≠ t.2 ∧ t.1 / t.2 = z)).card ≤ κ)
    (i k : Fin b) (hik : i ≠ k) :
    ((Finset.univ : Finset (Fin c)).filter (fun j => α < J i j ∧
      α < J k j)).card ≤ κ := by
  classical
  refine le_trans (Finset.card_le_card_of_injOn (fun j => (v i / w j, v k / w j)) ?_ ?_)
    (hmult (v i / v k))
  · intro j hj
    obtain ⟨hi, hk⟩ := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hhigh i j hi, hhigh k j hk⟩,
      fun he => hik (hvi ((div_left_inj₀ (hw0 j)).mp he)),
      div_div_div_cancel_right₀ (hw0 j) _ _⟩
  · intro j _ l _ he
    have h : v i / w j = v i / w l := congrArg Prod.fst he
    apply hwi
    apply inv_injective
    apply mul_left_cancel₀ (hv0 i)
    simpa [div_eq_mul_inv] using h

/-- The first row is constant one. In the second row the chosen columns have
weight one, and all remaining columns have weight exactly α. -/
def twoRows {c : ℕ} (α : ℚ) (S : Finset (Fin c)) (i : Fin 2) (j : Fin c) : ℚ :=
  if i = 0 ∨ j ∈ S then 1 else α

/-- The saving is attained for two rows and every threshold below 1. -/
theorem twoRows_attains {c : ℕ} (α : ℚ) (hα : α < 1) (S : Finset (Fin c)) :
    (∀ i j, twoRows α S i j ≤ 1) ∧
    (∀ i k, i ≠ k →
      (Finset.univ.filter (fun j => α < twoRows α S i j ∧ α < twoRows α S k j)).card = S.card) ∧
    (∑ i, ∑ j, twoRows α S i j) = 2 * (c : ℚ) - 2 * (c - (S.card : ℚ)) * (1 - α) / 2 := by
  classical
  have high (i : Fin 2) (j : Fin c) : α < twoRows α S i j ↔ i = 0 ∨ j ∈ S := by
    by_cases h : i = 0 ∨ j ∈ S <;> simp [twoRows, h, hα]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = 0 ∨ j ∈ S <;> simp [twoRows, h, hα.le]
  · intro i k hik
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, high]
    constructor
    · rintro ⟨hi | h, hk | h⟩
      · exact (hik (hi.trans hk.symm)).elim
      all_goals exact h
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  · have second (j : Fin c) : twoRows α S 1 j =
        α + (1 - α) * (if j ∈ S then (1 : ℚ) else 0) := by
      by_cases h : j ∈ S <;> simp [twoRows, h]
    rw [Fin.sum_univ_two]
    simp only [twoRows, true_or, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at *
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin c))) rfl (fun j _ => second j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hh
    linarith only [hh]

end GoldbachCircleToolkit.WeightedOverlapKit
