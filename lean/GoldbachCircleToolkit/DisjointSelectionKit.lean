import Mathlib

/-!
# Disjoint choices from countably many families of finite sets

At stage `i`, the union of all earlier choices has at most `∑ j ∈ range i, k j` elements.
`disjoint_selection_of_sum` uses this bound to select a small member of each family
disjoint from the earlier choices. `disjoint_selection` handles a common size bound.

Original contribution by @JJYYY-JJY, released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.DisjointSelection

open Finset

variable {β : Type*}

/-- Greedily select pairwise disjoint sets, allowing unequal size bounds. -/
theorem disjoint_selection_of_sum (k : ℕ → ℕ) (A : ℕ → Set (Finset β))
    (hsupply : ∀ i : ℕ, ∀ U : Finset β, U.card ≤ ∑ j ∈ range i, k j →
      ∃ s ∈ A i, s.card ≤ k i ∧ Disjoint s U) :
    ∃ f : ℕ → Finset β, (∀ i, f i ∈ A i ∧ (f i).card ≤ k i) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  classical
  let next (i : ℕ) (U : Finset β) :=
    if h : U.card ≤ ∑ j ∈ range i, k j then (hsupply i U h).choose else ∅
  have good (i : ℕ) (U : Finset β) (h : U.card ≤ ∑ j ∈ range i, k j) :
      next i U ∈ A i ∧ (next i U).card ≤ k i ∧ Disjoint (next i U) U := by
    rw [show next i U = _ from dite_eq_left h]
    exact (hsupply i U h).choose_spec
  let used : ℕ → Finset β := Nat.rec ∅ fun i U ↦ U ∪ next i U
  let f (i : ℕ) := next i (used i)
  have step (i : ℕ) : used (i + 1) = used i ∪ f i := rfl
  have bound (i : ℕ) : (used i).card ≤ ∑ j ∈ range i, k j := by
    induction i with
    | zero => simp [used]
    | succ i ih =>
      rw [step, sum_range_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add ih (good i _ ih).2.1)
  have mono : Monotone used := monotone_nat_of_le_succ fun i ↦ by
    rw [step]
    exact subset_union_left
  have hdis {i j : ℕ} (hij : i < j) : Disjoint (f i) (f j) := by
    have hs : f i ⊆ used (i + 1) := by rw [step]; exact subset_union_right
    exact (good j _ (bound j)).2.2.symm.mono_left (hs.trans (mono hij))
  refine ⟨f, fun i ↦ ⟨(good i _ (bound i)).1, (good i _ (bound i)).2.1⟩, ?_⟩
  intro i j hne
  exact (lt_or_gt_of_ne hne).elim hdis (fun h ↦ (hdis h).symm)

/-- With a common size bound `k`, it suffices to avoid `i * k` elements at step `i`. -/
theorem disjoint_selection (k : ℕ) (A : ℕ → Set (Finset β))
    (hsupply : ∀ i : ℕ, ∀ U : Finset β, U.card ≤ i * k →
      ∃ s ∈ A i, s.card ≤ k ∧ Disjoint s U) :
    ∃ f : ℕ → Finset β, (∀ i, f i ∈ A i ∧ (f i).card ≤ k) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  exact disjoint_selection_of_sum (fun _ ↦ k) A (fun i U h ↦ hsupply i U (by simpa using h))

end GoldbachCircleToolkit.DisjointSelection
