/-
Sum prescribed quotient dimensions along a finite filtration of a coordinate space.
Main results include GradedRank.filtration.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

namespace GoldbachCircleToolkit

namespace GradedRank

/-- Add the successive quotient dimensions in the prescribed order. -/
theorem filtration (K : Type) [Field K] (N q : ℕ)
    (L : ℕ → Submodule K (Fin N → K)) (g : Fin q → ℕ)
    (h0 : L 0 = ⊥) (hq : L q = ⊤)
    (hs : ∀ i : Fin q, L i.val ≤ L (i.val + 1) ∧
      Module.finrank K (↥(L (i.val + 1)) ⧸
        ((L i.val).comap (L (i.val + 1)).subtype)) = g i) :
    N = ∑ i, g i := by
  let d := fun r => Module.finrank K (L r)
  have step (i : Fin q) : g i + d i.val = d (i.val + 1) := by
    obtain ⟨hi, hg⟩ := hs i
    have h := ((L i.val).comap (L (i.val + 1)).subtype).finrank_quotient_add_finrank
    rw [hg, (Submodule.comapSubtypeEquivOfLe hi).finrank_eq] at h
    exact h
  have aux (r : ℕ) (hr : r ≤ q) :
      ∑ k ∈ Finset.range r, (d (k+1) - d k) = d r := by
    induction r with
    | zero => unfold d; rw [h0, finrank_bot]; simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr), Nat.add_sub_of_le]
      exact (step ⟨r, hr⟩) ▸ Nat.le_add_left _ _
  calc
    N = d q := by unfold d; rw [hq, finrank_top, Module.finrank_pi, Fintype.card_fin]
    _ = ∑ k ∈ Finset.range q, (d (k+1) - d k) := (aux q le_rfl).symm
    _ = ∑ i, g i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [← step i, Nat.add_sub_cancel]

end GradedRank

end GoldbachCircleToolkit
