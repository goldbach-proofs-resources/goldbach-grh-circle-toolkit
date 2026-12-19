import GoldbachCircleToolkit.GreedyPriorityKit

/-!
# Unit site capacities and a comparison with any matching

A positive edge missed at its key is dominated in weight by some
edge at its site if the site threshold is nonnegative. This yields a
factor of two in the comparison below. The output itself need only
satisfy the stated weight capacities, not a degree bound at the sites.
-/

namespace GoldbachCircleToolkit.GreedyPriorityDemo

open Finset GreedyPriority
open scoped Classical

variable {α β γ : Type*} {S R T : Finset α} {key : α → β}
  {site : α → γ} {v : α → ℝ} {q : γ → ℝ}

theorem unit_capacity (S : Finset α) (key : α → β) (site : α → γ) (v : α → ℝ)
    (nn : ∀ a ∈ S,0 ≤ v a) (cap : ∀ a ∈ S,v a ≤ 1) :
    ∃ R ⊆ S,Set.InjOn key ↑R ∧ (∀ i,volume R site v i ≤ 1) ∧
      ∀ e ∈ S,price R key v (key e) < v e →
        ∃ a ∈ R,key a ≠ key e ∧ site a=site e ∧ v e ≤ v a := by
  obtain ⟨R,p⟩ := build S key site v (fun _ => 0) nn cap
  refine ⟨R,p.sub,p.unique,fun i => by simpa using p.limit i,?_⟩
  intro e he big
  have pos := p.visible he big
  rw [←batch_sum] at pos
  obtain ⟨a,ha⟩ := nonempty_of_ne_empty (show batch R site v (site e) (v e) ≠ ∅ by
    intro eq
    simp [eq] at pos)
  exact ⟨a,(mem_filter.mp ha).1,p.away a ha big,(mem_filter.mp ha).2⟩

private theorem at_distinct {δ : Type*} {f : α → δ}
    (nn : ∀ a ∈ R,0 ≤ v a) (inj : Set.InjOn f ↑T) :
    ∑ a ∈ T,volume R f v (f a) ≤ ∑ a ∈ R,v a := by
  rw [←sum_image inj,←volume_sum (I:=T.image f ∪ R.image f)
    (site:=f) (R:=R) (fun _ ha => mem_union_right _ (mem_image_of_mem f ha)) v]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => price_nn nn f i)

theorem compare_matching (p : Plan S key site v q R)
    (nn : ∀ a ∈ S,0 ≤ v a) (qp : ∀ i,0 ≤ q i)
    (sub : T ⊆ S) (left : Set.InjOn key ↑T) (right : Set.InjOn site ↑T) :
    ∑ a ∈ T,v a ≤ 2 * ∑ a ∈ R,v a := by
  have nz (a : α) (ha : a ∈ R) := nn a (p.sub ha)
  have le (e : α) (he : e ∈ T) :
      v e ≤ volume R key v (key e)+volume R site v (site e) := by
    rcases le_or_gt (v e) (price R key v (key e)) with small|big
    · exact le_add_of_le_of_nonneg small (price_nn nz site _)
    have pos := (qp _).trans_lt (p.visible (sub he) big)
    rw [←batch_sum] at pos
    obtain ⟨a,ha⟩ := nonempty_of_ne_empty (show batch R site v (site e) (v e) ≠ ∅ by
      intro eq
      simp [eq] at pos)
    apply le_add_of_nonneg_of_le (price_nn nz key _)
    rw [volume,←sum_filter]
    exact (mem_filter.mp ha).2.2.trans (single_le_sum (fun x hx => nz x (mem_filter.mp hx).1)
      (mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩))
  apply (sum_le_sum le).trans
  rw [sum_add_distrib,two_mul]
  exact add_le_add (at_distinct nz left) (at_distinct nz right)

end GoldbachCircleToolkit.GreedyPriorityDemo
