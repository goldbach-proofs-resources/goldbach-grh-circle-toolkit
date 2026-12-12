import Mathlib

/-!
# Counting unordered packings of finite sets

`count_extensions` counts a packing with a marked member in two ways.
`packings_card_prod_bounds` turns stage-dependent extension bounds into
bounds on the number of packings. `packings_card_bounds` treats constant bounds.
The family may contain the empty set.

Original contribution by @JJYYY-JJY, released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.FinitePackings

open Finset

variable {β : Type*} {A : Finset (Finset β)} {t : ℕ} {T : Finset (Finset β)}

/-- Subfamilies of size `t` whose members are pairwise disjoint. -/
noncomputable def packings (A : Finset (Finset β)) (t : ℕ) : Finset (Finset (Finset β)) := by
  classical
  exact (A.powersetCard t).filter fun T ↦ (T : Set (Finset β)).PairwiseDisjoint id

theorem mem_packings :
    T ∈ packings A t ↔
      T ⊆ A ∧ T.card = t ∧ (T : Set (Finset β)).PairwiseDisjoint id := by
  simp only [packings, mem_filter, mem_powersetCard, and_assoc]

@[simp] theorem packings_zero (A : Finset (Finset β)) : packings A 0 = {∅} := by
  ext T
  simp [mem_packings]
  aesop

variable [DecidableEq β]

/-- Available new members, excluding the empty set if it has already been used. -/
def extensions (A T : Finset (Finset β)) : Finset (Finset β) :=
  A.filter fun s ↦ s ∉ T ∧ Disjoint s (T.biUnion id)

private theorem insert_mem_packings {s : Finset β} (hs : s ∈ A) (hf : s ∉ T) :
    insert s T ∈ packings A (t + 1) ↔ T ∈ packings A t ∧ Disjoint s (T.biUnion id) := by
  rw [mem_packings, mem_packings, coe_insert,
    Set.pairwiseDisjoint_insert_of_notMem (show s ∉ (T : Set (Finset β)) from hf),
    card_insert_of_notMem hf, insert_subset_iff, disjoint_biUnion_right]
  simp only [hs, true_and, Nat.add_right_cancel_iff, mem_coe, id_eq, and_assoc]

private theorem count_with_mark {s : Finset β} (hs : s ∈ A) :
    ((packings A t).filter fun T ↦ s ∉ T ∧ Disjoint s (T.biUnion id)).card =
      ((packings A (t + 1)).filter fun T ↦ s ∈ T).card := by
  refine card_bij' (fun T _ ↦ insert s T) (fun T _ ↦ T.erase s) ?_ ?_
    (fun T hT ↦ erase_insert (mem_filter.mp hT).2.1)
    (fun T hT ↦ insert_erase (mem_filter.mp hT).2)
  · intro T hT
    obtain ⟨h, hf, hd⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨(insert_mem_packings hs hf).mpr ⟨h, hd⟩, mem_insert_self _ _⟩
  · intro T hT
    obtain ⟨h, hm⟩ := mem_filter.mp hT
    have he : insert s (T.erase s) ∈ packings A (t + 1) := by rw [insert_erase hm]; exact h
    obtain ⟨h', hd⟩ := (insert_mem_packings hs (notMem_erase _ _)).mp he
    exact mem_filter.mpr ⟨h', notMem_erase _ _, hd⟩

/-- Double count a packing of size `t + 1` together with a marked member. -/
theorem count_extensions (A : Finset (Finset β)) (t : ℕ) :
    (∑ T ∈ packings A t, (extensions A T).card) = (t + 1) * (packings A (t + 1)).card := by
  calc
    _ = ∑ T ∈ packings A t, ∑ s ∈ A,
        if s ∉ T ∧ Disjoint s (T.biUnion id) then 1 else 0 := by
      simp only [extensions, ← sum_filter, sum_const_nat (m := 1) (by intros; rfl), mul_one]
    _ = ∑ s ∈ A, ∑ T ∈ packings A (t + 1), if s ∈ T then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs ↦ ?_
      simp only [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), mul_one,
        count_with_mark hs]
    _ = ∑ _T ∈ packings A (t + 1), (t + 1) := by
      rw [sum_comm]
      refine sum_congr rfl fun T hT ↦ ?_
      obtain ⟨hsub, hsize, _⟩ := mem_packings.mp hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
      simp [hsize]
    _ = _ := by rw [sum_const_nat (m := t + 1) (by intros; rfl), Nat.mul_comm]

/-- If every packing of size `i` admits between `L i` and `H i` extensions,
multiply these bounds and account for all `t!` orders of addition. -/
theorem packings_card_prod_bounds (A : Finset (Finset β)) (L H : ℕ → ℝ) (t : ℕ)
    (hL : ∀ i < t, 0 ≤ L i) (hH : ∀ i < t, 0 ≤ H i)
    (hstep : ∀ i < t, ∀ T ∈ packings A i,
      L i ≤ (extensions A T).card ∧ ((extensions A T).card : ℝ) ≤ H i) :
    (∏ i ∈ range t, L i) ≤ (t.factorial : ℝ) * (packings A t).card ∧
      (t.factorial : ℝ) * (packings A t).card ≤ ∏ i ∈ range t, H i := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun i hi ↦ hL i (by omega)) (fun i hi ↦ hH i (by omega))
      (fun i hi ↦ hstep i (by omega))
    have he : ((t + 1).factorial : ℝ) * (packings A (t + 1)).card =
        (t.factorial : ℝ) * ∑ T ∈ packings A t, ((extensions A T).card : ℝ) := by
      rw [← Nat.cast_sum, count_extensions, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [he, prod_range_succ, prod_range_succ]
    have hlo' : (packings A t).card * L t ≤
        ∑ T ∈ packings A t, ((extensions A T).card : ℝ) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := packings A t) (fun T hT ↦ (hstep t (Nat.lt_succ_self t) T hT).1)
    have hhi' :
        (∑ T ∈ packings A t, ((extensions A T).card : ℝ)) ≤ (packings A t).card * H t := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := packings A t) (fun T hT ↦ (hstep t (Nat.lt_succ_self t) T hT).2)
    constructor
    · refine (mul_le_mul_of_nonneg_right hlo (hL t (Nat.lt_succ_self t))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo' (by positivity)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hhi (hH t (Nat.lt_succ_self t)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hhi' (by positivity)

/-- Uniform lower and upper bounds on the number of extensions at every earlier
stage give corresponding bounds on the number of unordered packings. -/
theorem packings_card_bounds (A : Finset (Finset β))
    {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (t : ℕ)
    (hstep : ∀ i < t, ∀ T ∈ packings A i,
      L ≤ (extensions A T).card ∧ ((extensions A T).card : ℝ) ≤ H) :
    L ^ t ≤ (t.factorial : ℝ) * (packings A t).card ∧
      (t.factorial : ℝ) * (packings A t).card ≤ H ^ t := by
  simpa only [prod_const, card_range] using
    packings_card_prod_bounds A (fun _ ↦ L) (fun _ ↦ H) t
      (fun _ _ ↦ hL) (fun _ _ ↦ hH) hstep

end GoldbachCircleToolkit.FinitePackings
