import GoldbachCircleToolkit.FiniteAssignmentDeletionKit

/-!
# Testing a common deletion and its additive error

The first example uses a uniform hypothesis to obtain one deletion.
The second shows why a bound for the weight of an individual item enters
the estimate even when the test leaves zero weight.
-/

namespace GoldbachCircleToolkit.FiniteAssignmentDeletionDemo

open Finset FiniteAssignmentDeletion

/-- Two sites depending on the assignment may be replaced by five fixed
sites. With weight at most one per option, the bound goes from 12 to 20. -/
theorem finiteAssignmentDeletionKitDemo {ι σ : Type*} [DecidableEq σ] [Nonempty σ]
    (I : Finset ι) (S : Finset σ) (menu : ι → Finset σ) (w : ι → σ → ℝ)
    (live : ∀ i ∈ I, (menu i).Nonempty)
    (hw : ∀ i ∈ I, ∀ a ∈ menu i, a ∈ S ∧ 0 ≤ w i a ∧ w i a ≤ 1)
    (h : ∀ p : ι → σ, (∀ i ∈ I, p i ∈ menu i) →
      ∃ A : Finset σ, A.card ≤ 2 ∧ remaining I (fun _ s => s) w p A ≤ 12) :
    ∃ D ⊆ S, D.card ≤ 5 ∧ ∀ q : ι → σ, (∀ i ∈ I, q i ∈ menu i) →
      remaining I (fun _ s => s) w q D ≤ 20 := by
  obtain ⟨p, hp, D, hD, test⟩ :=
    exists_budget_test I menu (fun _ s => s) w S 2 5 (by decide) 12 1
      (by norm_num) zero_le_one live hw
  obtain ⟨size, bound⟩ := test (h p hp)
  refine ⟨D, hD, size, fun q hq => ?_⟩
  apply (bound q hq).trans
  norm_num

/-- One item can be sent to either site. Each assignment can be covered
with one deletion, but any fixed deletion of at most one site leaves
weight one for some assignment. This attains the bound for k = Q = B = 1
and M = 0. -/
theorem twoSitesSharpDemo :
    let cost := remaining ({()} : Finset Unit) (fun _ (s : Bool) => s) (fun _ _ => 1)
    (∀ p : Unit → Bool, ∃ A : Finset Bool, A.card ≤ 1 ∧ cost p A = 0) ∧
    ∀ D : Finset Bool, D.card ≤ 1 → ∃ q : Unit → Bool, cost q D = 1 := by
  intro cost
  constructor
  · exact fun p => ⟨{p ()}, by simp [cost, remaining]⟩
  intro D size
  by_cases h : true ∈ D
  · have outside : false ∉ D := by
      intro h'
      have both : ({true, false} : Finset Bool) ⊆ D :=
        insert_subset_iff.mpr ⟨h, singleton_subset_iff.mpr h'⟩
      have bad := (card_le_card both).trans size
      simp at bad
    exact ⟨fun _ => false, by simp [cost, remaining, outside]⟩
  exact ⟨fun _ => true, by simp [cost, remaining, h]⟩

end GoldbachCircleToolkit.FiniteAssignmentDeletionDemo
