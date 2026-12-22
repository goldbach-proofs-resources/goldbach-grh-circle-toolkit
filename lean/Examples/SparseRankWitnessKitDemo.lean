/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SparseRankWitnessKit

/-! Overlapping windows with independent local zero spaces and a sharp support example. -/

namespace GoldbachCircleToolkit.SparseRankWitness.Demo

open Module Finset

/-- Omit one label at a time. The cost of combining the windows is
independent of the number of labels and the ambient dimension. -/
theorem leave_one_out {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] (A : α → V →ₗ[K] Dual K V)
    (Y : α → Submodule K V) {k : ℕ} (size : 2 * k + 1 < Fintype.card α)
    (cost : ∀ i, finrank K V - finrank K (Y i) ≤ k)
    (zero : ∀ i a, a ≠ i → ∀ x ∈ Y i, ∀ y ∈ Y i, A a x y = 0) :
    finrank K (LinearMap.range (∑ a, A a)) ≤ 2 * k := by
  classical
  refine rank_le_of_local_vanishing (fun i => univ.erase i) A Y ?_ cost ?_
  · intro t ht
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < (univ : Finset α).card from ht.trans_lt size)
    exact ⟨i, fun a ha => mem_erase.mpr ⟨fun e => hi (e ▸ ha), mem_univ _⟩⟩
  · exact fun i a ha => zero i a (mem_erase.mp ha).1

/-- The coordinate projections attain the support bound over every field.
Omitting even one label makes the corresponding output coordinate vanish. -/
theorem coordinate_sharp (K : Type*) [Field K] (d : ℕ) :
    ∃ P : Fin (d + 1) → (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → K),
      d < finrank K (LinearMap.range (∑ i, P i)) ∧
        ∀ t : Finset (Fin (d + 1)), d < finrank K (LinearMap.range (∑ i ∈ t, P i)) →
          t.card = d + 1 := by
  let P (i : Fin (d + 1)) : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
    (LinearMap.single K (fun _ => K) i).comp (LinearMap.proj i)
  have hcoord (t : Finset (Fin (d + 1))) (x : Fin (d + 1) → K) (j : Fin (d + 1)) :
      (∑ i ∈ t, P i) x j = if j ∈ t then x j else 0 := by
    simp [LinearMap.sum_apply, Finset.sum_apply, P, Pi.single_apply]
  have htotal : ∑ i, P i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext j
    simp only [hcoord, mem_univ, ite_true, LinearMap.id_apply]
  refine ⟨P, ?_, ?_⟩
  · rw [htotal, LinearMap.range_id, finrank_top, Module.finrank_pi, Fintype.card_fin]
    exact Nat.lt_succ_self d
  · intro t ht
    have htop : LinearMap.range (∑ i ∈ t, P i) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) (by
        rw [Module.finrank_pi, Fintype.card_fin]
        exact ht)
    have hall : t = univ := by
      apply eq_univ_of_forall
      intro j
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop (fun _ => (1 : K))
      by_contra hj
      have he := congrFun hx j
      simp only [hcoord, hj, ite_false] at he
      exact zero_ne_one he
    rw [hall, card_univ, Fintype.card_fin]

end GoldbachCircleToolkit.SparseRankWitness.Demo
