import Mathlib

/-!
# Bounding a sum over a `Finset.biUnion` by the sum of the block sums

For a finite set `s` and a family of finite sets `t : α → Finset β`, the sum of a nonnegative
function `f` over the union `s.biUnion t` is at most the sum over `a ∈ s` of the sums over `t a`.
Elements lying in several blocks are counted once on the left and once per block on the right, so
the right-hand side is the larger one.

## Main declarations

* `sum_union_le_of_nonneg`: `∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x` for nonnegative `f`.
* `sum_biUnion_le_of_nonneg`: the same bound for a `Finset.biUnion` and `f : β → ℝ`.
* `sum_biUnion_le_nat`: the same bound for `g : β → ℕ`, with no nonnegativity hypothesis.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.SumBiUnionBound

/-- Auxiliary form of `sum_union_le_of_nonneg` for an arbitrary ordered additive commutative
monoid, so that the `ℝ` and `ℕ` versions below can share one proof. -/
private theorem sum_union_le_of_nonneg_aux {β N : Type*} [DecidableEq β]
    [AddCommMonoid N] [Preorder N] [AddLeftMono N]
    (u v : Finset β) (f : β → N) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x := by
  have hsub : (u ∪ v) \ u ⊆ v := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    exact hx.1.resolve_left hx.2
  have hsplit : ∑ x ∈ (u ∪ v) \ u, f x + ∑ x ∈ u, f x = ∑ x ∈ u ∪ v, f x :=
    Finset.sum_sdiff (f := f) (s₁ := u) (s₂ := u ∪ v) Finset.subset_union_left
  have hle : ∑ x ∈ (u ∪ v) \ u, f x ≤ ∑ x ∈ v, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
  calc
    ∑ x ∈ u ∪ v, f x = ∑ x ∈ (u ∪ v) \ u, f x + ∑ x ∈ u, f x := hsplit.symm
    _ ≤ ∑ x ∈ v, f x + ∑ x ∈ u, f x := add_le_add hle le_rfl
    _ = ∑ x ∈ u, f x + ∑ x ∈ v, f x := add_comm _ _

/-- The sum over a union of two finite sets is at most the sum of the two sums. -/
theorem sum_union_le_of_nonneg {β : Type*} [DecidableEq β] (u v : Finset β) (f : β → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x :=
  sum_union_le_of_nonneg_aux u v f hf

/-- Auxiliary form of `sum_biUnion_le_of_nonneg` for an arbitrary ordered additive commutative
monoid. -/
private theorem sum_biUnion_le_of_nonneg_aux {α β N : Type*} [DecidableEq β]
    [AddCommMonoid N] [Preorder N] [AddLeftMono N]
    (s : Finset α) (t : α → Finset β) (f : β → N) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  let := Classical.decEq α
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert]
      refine (sum_union_le_of_nonneg_aux (t a) (s.biUnion t) f hf).trans ?_
      rw [Finset.sum_insert ha]
      exact add_le_add le_rfl ih

/-- The sum over a `Finset.biUnion` is at most the sum of the sums over the individual blocks:
overlapping elements are counted once on the left but once per containing block on the right. -/
theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b :=
  sum_biUnion_le_of_nonneg_aux s t f hf

/-- The natural-number version of `sum_biUnion_le_of_nonneg`, which needs no nonnegativity
hypothesis. -/
theorem sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℕ) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b :=
  sum_biUnion_le_of_nonneg_aux s t g (fun _ => Nat.zero_le _)

end GoldbachCircleToolkit.SumBiUnionBound
