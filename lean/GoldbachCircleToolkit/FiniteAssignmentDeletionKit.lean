import Mathlib

/-!
# A common deletion for weighted finite assignments

Each item has a finite menu. An option selects a site and contributes a
nonnegative weight. A deletion discards all contributions at its sites.

* `exists_capped_assignment` gives one assignment with a credit for each item.
* `exists_common_deletion` compares all assignments after the same deletion
  with that one assignment after an arbitrary competing deletion.
* `exists_budget_test` gives a cardinality budget and a uniform numerical bound.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.FiniteAssignmentDeletion

open Finset

variable {ι α σ : Type*} [DecidableEq σ]

/-- The sum of the credits at a site under an assignment. -/
noncomputable def load (I : Finset ι) (site : ι → α → σ) (p : ι → α)
    (credit : ι → ℝ) (s : σ) : ℝ :=
  ∑ i ∈ I, if site i (p i) = s then credit i else 0

/-- Total weight surviving deletion of the sites in `D`. -/
noncomputable def remaining (I : Finset ι) (site : ι → α → σ) (w : ι → α → ℝ)
    (p : ι → α) (D : Finset σ) : ℝ :=
  ∑ i ∈ I, if site i (p i) ∈ D then 0 else w i (p i)

variable [Nonempty α] (I : Finset ι) (menu : ι → Finset α)
    (site : ι → α → σ) (w : ι → α → ℝ)

/-- Give each item the largest credit that currently fits at a site on its
menu. Subsequently the space remaining at every site can only decrease.
The last inequality therefore holds even for options not taken. -/
theorem exists_capped_assignment (cap : σ → ℝ) (hcap : ∀ s, 0 ≤ cap s)
    (live : ∀ i ∈ I, (menu i).Nonempty) (hw : ∀ i ∈ I, ∀ a ∈ menu i, 0 ≤ w i a) :
    ∃ (p : ι → α) (credit : ι → ℝ),
      (∀ i ∈ I, p i ∈ menu i ∧ 0 ≤ credit i ∧ credit i ≤ w i (p i)) ∧
      (∀ s, load I site p credit s ≤ cap s) ∧
      ∀ i ∈ I, ∀ a ∈ menu i,
        min (w i a) (cap (site i a) - load I site p credit (site i a)) ≤ credit i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary α, fun _ => 0, by simp [load, hcap]⟩
  | @insert x I hx ih =>
    obtain ⟨p, g, ok, room, prior⟩ := ih
      (fun i hi => live i (mem_insert_of_mem hi)) (fun i hi => hw i (mem_insert_of_mem hi))
    let space s := cap s - load I site p g s
    let offer a := min (w x a) (space (site x a))
    obtain ⟨a, ha, best⟩ := exists_max_image (menu x) offer (live x (mem_insert_self ..))
    have pos : 0 ≤ offer a :=
      le_min (hw x (mem_insert_self ..) a ha) (sub_nonneg.mpr (room _))
    let q := Function.update p x a
    let f := Function.update g x (offer a)
    have at_x : q x = a := Function.update_self ..
    have fx : f x = offer a := Function.update_self ..
    have same i (hi : i ∈ I) : q i = p i ∧ f i = g i := by
      have ne : i ≠ x := by rintro rfl; exact hx hi
      simp only [q, f, Function.update_of_ne ne, and_self]
    have step s : load (insert x I) site q f s =
        (if site x a = s then offer a else 0) + load I site p g s := by
      rw [load, sum_insert hx, at_x, fx]
      refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
      rw [(same i hi).1, (same i hi).2]
    refine ⟨q, f, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · rw [at_x, fx]
        exact ⟨ha, pos, min_le_left ..⟩
      rw [(same i h).1, (same i h).2]
      exact ok i h
    · intro s
      rw [step]
      split
      · rename_i hs
        subst s
        exact le_sub_iff_add_le.mp (min_le_right ..)
      rw [zero_add]
      exact room s
    intro i hi b hb
    have mono s : cap s - load (insert x I) site q f s ≤ space s := by
      rw [step]
      exact sub_le_sub_left (le_add_of_nonneg_left (by split; exact pos; exact le_rfl)) _
    apply (min_le_min_left _ (mono _)).trans
    rcases mem_insert.mp hi with rfl | h
    · rw [fx]
      exact best b hb
    rw [(same i h).2]
    exact prior i h b hb

/-- Allow a different threshold and upper weight at each site. The same
test assignment and the same set of sites work for all competing deletions.
The strict inequality is needed when the competing deletion leaves weight
exactly equal to its budget. -/
theorem exists_common_deletion (S : Finset σ) (threshold bound : σ → ℝ)
    (ht : ∀ s, 0 ≤ threshold s) (hb : ∀ s, 0 ≤ bound s)
    (live : ∀ i ∈ I, (menu i).Nonempty)
    (hw : ∀ i ∈ I, ∀ a ∈ menu i, site i a ∈ S ∧ 0 ≤ w i a ∧ w i a ≤ bound (site i a)) :
    ∃ p : ι → α, (∀ i ∈ I, p i ∈ menu i) ∧ ∃ D ⊆ S, ∀ A : Finset σ,
      ((D \ A).Nonempty → ∑ s ∈ D \ A, threshold s < remaining I site w p A) ∧
      ∀ q : ι → α, (∀ i ∈ I, q i ∈ menu i) →
        remaining I site w q D ≤ remaining I site w p A +
          ∑ s ∈ S ∩ A, (threshold s + bound s) := by
  classical
  let cap s := threshold s + bound s
  obtain ⟨p, g, ok, upper, offers⟩ :=
    exists_capped_assignment I menu site w cap (fun s => add_nonneg (ht s) (hb s))
      live (fun i hi a ha => (hw i hi a ha).2.1)
  let L := load I site p g
  let D := S.filter fun s => threshold s < L s
  have inside : D ⊆ S := filter_subset ..
  have picked i (hi : i ∈ I) := (ok i hi).1
  have loc i (hi : i ∈ I) := (hw i hi _ (picked i hi)).1
  refine ⟨p, picked, D, inside, ?_⟩
  intro A
  have outside : ∑ s ∈ S \ A, L s ≤ remaining I site w p A := by
    unfold L load
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    rw [sum_ite_eq]
    simp only [mem_sdiff, loc i hi, true_and]
    split_ifs <;> first | exact le_rfl | exact (ok i hi).2.2
  constructor
  · intro nonempty
    apply lt_of_lt_of_le (sum_lt_sum_of_nonempty nonempty
      (fun s hs => (mem_filter.mp (mem_sdiff.mp hs).1).2))
    apply le_trans _ outside
    refine sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff inside Subset.rfl) ?_
    intro s _ _
    exact sum_nonneg fun i hi => by split; exact (ok i hi).2.1; exact le_rfl
  intro q valid
  have dominated : remaining I site w q D ≤ ∑ s ∈ S, L s := by
    unfold L load
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    rw [sum_ite_eq, ite_eq_left (loc i hi)]
    split
    · exact (ok i hi).2.1
    rename_i keep
    obtain ⟨hs, _, size⟩ := hw i hi _ (valid i hi)
    have low : L (site i (q i)) ≤ threshold (site i (q i)) :=
      le_of_not_gt fun h => keep (mem_filter.mpr ⟨hs, h⟩)
    have fits : w i (q i) ≤ cap (site i (q i)) - L (site i (q i)) :=
      le_sub_iff_add_le.mpr ((add_le_add size low).trans_eq (add_comm ..))
    exact (min_eq_left fits).ge.trans (offers i hi _ (valid i hi))
  apply dominated.trans
  rw [← sum_inter_add_sum_sdiff S A L, add_comm]
  exact add_le_add outside (sum_le_sum fun s _ => upper s)

/-- Test one assignment against deletion of at most k sites. If its surviving
weight is at most M, a fixed deletion of at most Q sites works for every
assignment. Here B bounds the weight of a single option. The deletion can
be chosen before the test outcome is known. -/
theorem exists_budget_test (S : Finset σ) (k Q : ℕ) (hk : k ≤ Q)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (live : ∀ i ∈ I, (menu i).Nonempty)
    (hw : ∀ i ∈ I, ∀ a ∈ menu i, site i a ∈ S ∧ 0 ≤ w i a ∧ w i a ≤ B) :
    ∃ p : ι → α, (∀ i ∈ I, p i ∈ menu i) ∧ ∃ D ⊆ S,
      (∃ A : Finset σ, A.card ≤ k ∧ remaining I site w p A ≤ M) →
      D.card ≤ Q ∧ ∀ q : ι → α, (∀ i ∈ I, q i ∈ menu i) →
        remaining I site w q D ≤ M + k * (M / ((Q + 1 - k : ℕ) : ℝ) + B) := by
  let r := Q + 1 - k
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by unfold r; omega)
  let t := M / r
  have ht : 0 ≤ t := div_nonneg hM hr.le
  obtain ⟨p, hp, D, hD, compare⟩ :=
    exists_common_deletion I menu site w S (fun _ => t) (fun _ => B)
      (fun _ => ht) (fun _ => hB) live hw
  refine ⟨p, hp, D, hD, ?_⟩
  rintro ⟨A, hA, low⟩
  obtain ⟨strict, cost⟩ := compare A
  constructor
  · by_contra! h
    have count := card_sdiff_add_card_inter D A
    have small : (D ∩ A).card ≤ k := (card_le_card inter_subset_right).trans hA
    have many : r ≤ (D \ A).card := by unfold r; omega
    have bad := (strict (card_pos.mp (by omega))).trans_le low
    rw [sum_const, nsmul_eq_mul] at bad
    have cmp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr many) ht
    exact bad.not_ge ((mul_div_cancel₀ M hr.ne').symm.le.trans cmp)
  intro q hq
  apply (cost q hq).trans
  rw [sum_const, nsmul_eq_mul]
  exact add_le_add low (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hA)) (add_nonneg ht hB))

end GoldbachCircleToolkit.FiniteAssignmentDeletion
