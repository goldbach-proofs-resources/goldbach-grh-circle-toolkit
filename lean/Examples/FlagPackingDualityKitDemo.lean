/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FlagPackingDualityKit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A family of linear tests with a matching cover has an optimal nested packing. -/

open GoldbachCircleToolkit.FlagPackingDuality Module Submodule

namespace GoldbachCircleToolkit.FlagPackingDualityDemo

variable {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [Fintype ι]

/-- The load of a subspace under an individual test is its image dimension. -/
noncomputable def load (f : V →ₗ[K] W) (X : Submodule K V) : ℝ := finrank K (X.map f)

/-- A matching value certifies a flag saturating the budgets with positive prices.
The result applies to arbitrary division rings, including infinite ones. -/
theorem linear_test_flag (f : ι → V →ₗ[K] W) (w k : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (cover : ∀ X : Submodule K V, (finrank K X : ℝ) ≤ ∑ i, w i * load (f i) X)
    (S : Multiset (Submodule K V)) (pack : ∀ i, total (load (f i)) S ≤ k i)
    (matchCost : (↑(total (fun X : Submodule K V => finrank K X) S) : ℝ) =
      ∑ i, w i * k i) :
    ∃ T : Multiset (Submodule K V), T.card = S.card ∧
      (∀ X ∈ T, ∀ Y ∈ T, X ≤ Y ∨ Y ≤ X) ∧
      (∀ i, 0 < w i → total (load (f i)) T = k i) ∧
      (∀ X ∈ T, (finrank K X : ℝ) = ∑ i, w i * load (f i) X) := by
  let d := fun X : Submodule K V => finrank K X
  have hd : ∀ X Y, d (X ⊓ Y) + d (X ⊔ Y) = d X + d Y := by
    intro X Y
    rw [add_comm]
    exact finrank_sup_add_finrank_inf_eq X Y
  have hm : StrictMono d := fun _ _ h => finrank_lt_finrank_of_lt h
  have hc (i : ι) (X Y : Submodule K V) :
      load (f i) (X ⊓ Y) + load (f i) (X ⊔ Y) ≤ load (f i) X + load (f i) Y := by
    unfold load
    rw [add_comm]
    have h : finrank K ((X ⊔ Y : Submodule K V).map (f i)) +
        finrank K ((X ⊓ Y : Submodule K V).map (f i)) ≤
        finrank K (X.map (f i)) + finrank K (Y.map (f i)) := by
      rw [Submodule.map_sup, ← finrank_sup_add_finrank_inf_eq (X.map (f i)) (Y.map (f i))]
      exact Nat.add_le_add_left (finrank_mono (map_inf_le (f i))) _
    exact_mod_cast h
  obtain ⟨T, hs, _, _, ht, hp, hr, _⟩ :=
    exists_optimal_flag d (fun i => load (f i)) w k hd hm hc hw cover S pack matchCost
  exact ⟨T, hs, ht, hp, hr⟩

end GoldbachCircleToolkit.FlagPackingDualityDemo
