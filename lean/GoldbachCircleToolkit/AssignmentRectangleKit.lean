/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-! The theorem rectangle turns a lower bound on every permutation cost in a bounded square array into a rectangle above a strict threshold. -/
namespace GoldbachCircleToolkit.AssignmentRectangle

/-! A maximal Hall deficiency controls the excess of the minimum assignment cost. -/
section Main
open Finset
variable {α : Type*} [Fintype α]

private theorem complete (N : α → Finset α) [DecidableEq α] (d : ℕ)
    (hd : ∀ A : Finset α, A.card ≤ (A.biUnion N).card + d) :
    ∃ σ : Equiv.Perm α, ∃ E : Finset α, E.card ≤ d ∧ ∀ i ∉ E, σ i ∈ N i := by
  classical
  let M := fun i => (N i).disjSum (univ : Finset (Fin d))
  have hh : ∀ A : Finset α, A.card ≤ (A.biUnion M).card := by
    intro A
    rcases A.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he]
    have hs : (A.biUnion N).disjSum (univ : Finset (Fin d)) ⊆ A.biUnion M := by
      intro x hx
      rcases mem_disjSum.mp hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp ha
        exact mem_biUnion.mpr ⟨j, hj, inl_mem_disjSum.mpr hj'⟩
      · exact mem_biUnion.mpr ⟨i, hi, inr_mem_disjSum.mpr hb⟩
    refine le_trans ?_ (card_le_card hs)
    simpa only [card_disjSum, card_univ, Fintype.card_fin] using hd A
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hh
  let P := {x : α × α // f x.1 = Sum.inl x.2}
  have hi : Function.Injective (fun x : P => x.val.1) := by
    intro x y h
    exact Subtype.ext (Prod.ext h (Sum.inl.inj (x.property.symm.trans
      ((congrArg f h).trans y.property))))
  have hj : Function.Injective (fun x : P => x.val.2) := by
    intro x y h
    exact Subtype.ext (Prod.ext (hf (x.property.trans
      ((congrArg Sum.inl h).trans y.property.symm))) h)
  let _ : Finite P := Finite.of_injective _ hi
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hi hj
  let E := univ.filter fun i => ∃ j, f i = Sum.inr j
  refine ⟨σ, E, ?_, ?_⟩
  · have hs : E.image f ⊆ (univ : Finset (Fin d)).image (Sum.inr : Fin d → α ⊕ Fin d) := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj'⟩ := (mem_filter.mp hi').2
      exact mem_image.mpr ⟨j, mem_univ _, hj'.symm⟩
    rw [← card_image_of_injective E hf]
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  · intro i hi'
    rcases mem_disjSum.mp (hm i) with ⟨j, hj', he⟩ | ⟨j, _, he⟩
    · have he' : σ i = j := hσ ⟨(i, j), he.symm⟩
      rwa [he']
    · exact (hi' (mem_filter.mpr ⟨mem_univ _, j, he.symm⟩)).elim

/-- A high minimum assignment cost forces excess side length in a strict superlevel rectangle. -/
theorem rectangle (R : α → α → ℝ) {T U τ : ℝ}
    (hperm : ∀ σ : Equiv.Perm α, T ≤ ∑ i, R i (σ i))
    (hU : ∀ i j, R i j ≤ U) (hT : (Fintype.card α : ℝ) * τ < T) :
    ∃ A B : Finset α, (∀ i ∈ A, ∀ j ∈ B, τ < R i j) ∧
      Fintype.card α < A.card + B.card ∧
      ((A.card : ℝ) + B.card - Fintype.card α) * (U - τ) ≥ T - (Fintype.card α : ℝ) * τ := by
  classical
  have hu : τ < U := by
    by_contra! h
    have ht := (hperm (Equiv.refl α)).trans (sum_le_sum (s := univ)
      (fun i _ => (hU i ((Equiv.refl α) i)).trans h))
    exact hT.not_ge (by simpa only [sum_const, card_univ, nsmul_eq_mul] using ht)
  let N := fun i => univ.filter fun j => R i j ≤ τ
  let δ := fun A : Finset α => A.card - (A.biUnion N).card
  obtain ⟨A, _, hm⟩ := exists_max_image univ δ univ_nonempty
  have hd : ∀ C : Finset α, C.card ≤ (C.biUnion N).card + δ A := by
    intro C
    have h : C.card - (C.biUnion N).card ≤ δ A := hm C (mem_univ _)
    omega
  obtain ⟨σ, E, hE, hσ⟩ := complete N (δ A) hd
  have hb : T ≤ (Fintype.card α : ℝ) * τ + (δ A : ℝ) * (U - τ) := by
    calc
      _ ≤ ∑ i, R i (σ i) := hperm σ
      _ ≤ ∑ i, (τ + if i ∈ E then U - τ else 0) := by
        refine sum_le_sum fun i _ => ?_
        split
        · linarith only [hU i (σ i)]
        · rename_i h
          rw [add_zero]
          exact (mem_filter.mp (hσ i h)).2
      _ = (Fintype.card α : ℝ) * τ + (E.card : ℝ) * (U - τ) := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
          sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hE) (sub_nonneg.mpr hu.le)) _
  have hpos : 0 < δ A := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul, add_zero] at hb
    exact hT.not_ge hb
  let B := (A.biUnion N)ᶜ
  have he : B.card + (A.biUnion N).card = Fintype.card α := card_compl_add_card _
  have he' : A.card + B.card = Fintype.card α + δ A := by
    unfold δ at *
    omega
  refine ⟨A, B, ?_, by omega, ?_⟩
  · intro i hi j hj
    exact lt_of_not_ge fun h => (mem_compl.mp hj)
      (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  · rw [← Nat.cast_add, he', Nat.cast_add, add_sub_cancel_left]
    linarith only [hb]

end Main

end GoldbachCircleToolkit.AssignmentRectangle
