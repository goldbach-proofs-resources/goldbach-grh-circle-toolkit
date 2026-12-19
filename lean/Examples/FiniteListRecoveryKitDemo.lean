import GoldbachCircleToolkit.FiniteListRecoveryKit
import Mathlib.Data.Fintype.Fin

/-!
# Examples of finite list recovery

A restriction bound with varying alphabets, followed by an equality
case for the pair bound. Original examples by catouse, Apache-2.0.
-/

open Finset GoldbachCircleToolkit.FiniteListRecovery

namespace GoldbachCircleToolkit.FiniteListRecoveryDemo

/-- Two agreements already identify a word. Every word on the
shortlist passes at least four of the six tests. -/
theorem sixTestsDemo {α : Type*} {σ : Fin 6 → Type*} [∀ i, DecidableEq (σ i)]
    (S : Finset α) (f : α → ∀ i, σ i) (L : ∀ i, Finset (σ i))
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agreement univ (f x) (f y) < 2)
    (score : ∀ x ∈ S, 4 ≤ (hits univ L (f x)).card)
    (cap : ∀ i, (L i).card ≤ 3) : S.card ≤ 22 := by
  have h := uniform_bound sep score (fun i _ => cap i)
  change S.card * 6 ≤ 15 * 3 ^ 2 at h
  omega

private def word (x i : Fin 3) : Bool := decide (i = x)

private def accepted (_ : Fin 3) : Finset Bool := {false}

/-- With three binary unit vectors, each word scores two, and
two different words agree just once. Both sides equal twelve. -/
theorem triangleDemo :
    (univ : Finset (Fin 3)).card * 2 ^ 2 =
      (∑ i : Fin 3, (accepted i).card) * (2 + ((univ : Finset (Fin 3)).card - 1) * 1) := by
  have sep : ∀ x ∈ univ, ∀ y ∈ univ, x ≠ y →
      agreement (σ := fun _ => Bool) univ (word x) (word y) ≤ 1 := by decide
  have score : ∀ x ∈ univ, 2 ≤ (hits (σ := fun _ => Bool) univ accepted (word x)).card :=
    by decide
  exact le_antisymm (pair_bound (f := word) (L := accepted) sep score) (by decide)

end GoldbachCircleToolkit.FiniteListRecoveryDemo
