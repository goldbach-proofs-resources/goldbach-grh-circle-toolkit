/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Detecting rank excess by a small partial sum

The main theorem `small_rank_witness` extracts a subset of at most d + 1
indices whose partial sum still has rank above d. The summands are unchanged.
Group multilinear terms by their exact sets of indices so cancellation within
a fiber survives. No division by a factorial or assumption on field size.
See docs/attribution.d/SparseRankWitnessKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.SparseRankWitness
open Finset Module

variable {α ι K V W : Type*} [Fintype α] [Fintype ι] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Field K] [Module K W] in
private theorem fiber_vanish [DecidableEq α] {β : Type*} [Fintype β]
    (g : β → W) (s : β → Finset α) (d : ℕ) (hs : ∀ b, (s b).card ≤ d)
    (h : ∀ t : Finset α, t.card ≤ d → ∑ b with s b ⊆ t, g b = 0) :
    ∑ b, g b = 0 := by
  classical
  have each (u : Finset α) : ∑ b with s b = u, g b = 0 := by
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      by_cases hu : u.card ≤ d
      · have eqn := sum_fiberwise_of_maps_to
          (s := univ.filter (fun b => s b ⊆ u)) (t := u.powerset) (g := s)
          (fun b hb => mem_powerset.mpr (mem_filter.mp hb).2) g
        rw [h u hu] at eqn
        have eq (v : Finset α) (hv : v ∈ u.powerset) :
            ((univ.filter (fun b => s b ⊆ u)).filter fun b => s b = v) =
            (univ.filter fun b => s b = v) := by
          ext b
          simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          exact fun he => he.symm ▸ mem_powerset.mp hv
        have e : (∑ v ∈ u.powerset, ∑ b with s b = v, g b) = 0 := by
          refine Eq.trans (sum_congr rfl ?_) eqn
          intro v hv
          rw [eq v hv]
        rw [sum_eq_single_of_mem u (mem_powerset.mpr (Subset.refl _))
          (fun v hv hne => ih v (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hv, hne⟩))] at e
        exact e
      · apply sum_eq_zero
        intro b hb
        exact (hu ((mem_filter.mp hb).2 ▸ hs b)).elim
  rw [← sum_fiberwise univ s g]
  exact sum_eq_zero fun u _ => each u

/-- A nonzero multilinear observation of the complete sums survives on a
single shared set of indices no larger than the number of slots. -/
theorem small_multilinear_witness (f : MultilinearMap (RingHom.id K) (fun _ : ι => V) W)
    (a : ι → α → V) (h : f (fun i => ∑ j, a i j) ≠ 0) :
    ∃ t : Finset α, t.card ≤ Fintype.card ι ∧ f (fun i => ∑ j ∈ t, a i j) ≠ 0 := by
  classical
  by_contra! bad
  apply h
  rw [f.map_sum a]
  apply fiber_vanish (s := fun r => univ.image r) (d := Fintype.card ι)
    (hs := fun _ => card_image_le)
  intro t ht
  specialize bad t ht
  rw [f.map_sum_finset a (fun _ => t)] at bad
  have e : (univ.filter fun r : ι → α => univ.image r ⊆ t) =
      Fintype.piFinset (fun _ : ι => t) := by
    ext r
    simp [image_subset_iff, Fintype.mem_piFinset]
  rw [e]
  exact bad

variable [FiniteDimensional K V]

/-- Rank above d is witnessed by the unchanged sum on at most d + 1 labels.
Neither the image spaces nor the kernels have to be compatible. -/
theorem small_rank_witness (A : α → V →ₗ[K] W) {d : ℕ}
    (h : d < finrank K (LinearMap.range (∑ a, A a))) :
    ∃ t : Finset α, t.card ≤ d + 1 ∧ d < finrank K (LinearMap.range (∑ a ∈ t, A a)) := by
  classical
  let M : V →ₗ[K] W := ∑ a, A a
  have hc : finrank K (Fin (d + 1) → K) ≤ finrank K M.range := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact h
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp hc
  let G := M.range.subtype.comp g
  obtain ⟨L, hL⟩ := G.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (M.range.injective_subtype.comp hg))
  let e : Matrix (Fin (d+1)) (Fin (d+1)) K := 1
  choose v hv using fun i => LinearMap.mem_range.mp (g (e i)).property
  let F := (Matrix.detRowAlternating (R := K) (n := Fin (d+1))).compLinearMap L
  have hn : F.toMultilinearMap (fun i => ∑ a, A a (v i)) ≠ 0 := by
    have eq : (fun i => L (∑ a, A a (v i))) = e := by
      funext i
      rw [← LinearMap.sum_apply]
      change L (M (v i)) = e i
      rw [hv]
      exact DFunLike.congr_fun hL (e i)
    change Matrix.detRowAlternating (fun i => L (∑ a, A a (v i))) ≠ 0
    rw [eq]
    change Matrix.det (1 : Matrix (Fin (d+1)) (Fin (d+1)) K) ≠ 0
    simp
  obtain ⟨t, ht, ht'⟩ := small_multilinear_witness F.toMultilinearMap
    (fun i a => A a (v i)) hn
  refine ⟨t, by simpa using ht, ?_⟩
  let B : V →ₗ[K] W := ∑ a ∈ t, A a
  have hi : LinearIndependent K (fun i => B (v i)) := by
    by_contra bad
    apply ht'
    simp only [← LinearMap.sum_apply]
    exact F.map_linearDependent _ bad
  have hr : LinearIndependent K (fun i => B.rangeRestrict (v i)) :=
    LinearIndependent.of_comp B.range.subtype hi
  simpa using hr.fintype_card_le_finrank

/-- A cover of all small supports suffices if each window bounds every subsum. -/
theorem rank_le_of_cover {H : Type*} (S : H → Finset α) (A : α → V →ₗ[K] W) {d : ℕ}
    (cover : ∀ t : Finset α, t.card ≤ d + 1 → ∃ i, t ⊆ S i)
    (bound : ∀ i t, t ⊆ S i → finrank K (LinearMap.range (∑ a ∈ t, A a)) ≤ d) :
    finrank K (LinearMap.range (∑ a, A a)) ≤ d := by
  by_contra! h
  obtain ⟨t, ht, hl⟩ := small_rank_witness A h
  obtain ⟨i, hi⟩ := cover t ht
  exact (bound i t hi).not_gt hl

open Submodule

/-- Window-specific subspaces can differ. On each window every summand
maps the given input space into a small target space. -/
theorem rank_le_of_compressions {H : Type*} (S : H → Finset α) (A : α → V →ₗ[K] W)
    (Y : H → Submodule K V) (Z : H → Submodule K W) [∀ i, FiniteDimensional K (Z i)]
    {d : ℕ} (cover : ∀ t : Finset α, t.card ≤ d + 1 → ∃ i, t ⊆ S i)
    (cost : ∀ i, finrank K V - finrank K (Y i) + finrank K (Z i) ≤ d)
    (maps : ∀ i, ∀ a ∈ S i, ∀ x ∈ Y i, A a x ∈ Z i) :
    finrank K (LinearMap.range (∑ a, A a)) ≤ d := by
  apply rank_le_of_cover S A cover
  intro i t ht
  let B := ∑ a ∈ t, A a
  have incl : (Y i).map B ≤ Z i := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp [B]
    rw [LinearMap.sum_apply]
    exact (Z i).sum_mem fun a ha => maps i a (ht ha) x hx
  have eq : finrank K ((Y i).map B) + finrank K ↥(Y i ⊓ LinearMap.ker B) = finrank K (Y i) := by
    have e := (B.comp (Y i).subtype).finrank_range_add_finrank_ker
    rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
      ← finrank_map_subtype_eq (Y i), map_comap_subtype] at e
  have h₁ := finrank_mono incl
  have h₂ := finrank_mono (inf_le_right : Y i ⊓ LinearMap.ker B ≤ LinearMap.ker B)
  have h₃ := B.finrank_range_add_finrank_ker
  specialize cost i
  change finrank K B.range ≤ d
  omega

/-- Common two-sided vanishing on each window of a small-support cover
bounds the rank of the full sum by twice the local codimension. -/
theorem rank_le_of_local_vanishing {H : Type*} (S : H → Finset α)
    (A : α → V →ₗ[K] Dual K V) (Y : H → Submodule K V) {k : ℕ}
    (cover : ∀ t : Finset α, t.card ≤ 2 * k + 1 → ∃ i, t ⊆ S i)
    (cost : ∀ i, finrank K V - finrank K (Y i) ≤ k)
    (zero : ∀ i, ∀ a ∈ S i, ∀ x ∈ Y i, ∀ y ∈ Y i, A a x y = 0) :
    finrank K (LinearMap.range (∑ a, A a)) ≤ 2 * k := by
  refine rank_le_of_compressions S A Y (fun i => (Y i).dualAnnihilator) cover ?_ ?_
  · intro i
    have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (Y i)
    specialize cost i
    omega
  · intro i a ha x hx
    rw [mem_dualAnnihilator]
    exact zero i a ha x hx

section IntegerDegrees

variable {H : Type*} (S : H → Finset α) {d : ℕ}
  (cover : ∀ T : Finset α, T.card ≤ d + 1 → ∃ i, T ⊆ S i)

include cover

/-- A violation is witnessed either by the whole positive support or by d+1 of its points. -/
theorem degree_budget (a : α → ℕ) (h : ∀ i, ∑ x ∈ S i, a x ≤ d) : ∑ x, a x ≤ d := by
  let P := univ.filter fun x => 0 < a x
  have local_bound (T : Finset α) (ht : T.card ≤ d + 1) : ∑ x ∈ T, a x ≤ d := by
    obtain ⟨i, hi⟩ := cover T ht
    exact (sum_le_sum_of_subset_of_nonneg hi fun x _ _ => Nat.zero_le (a x)).trans (h i)
  have hs : P.card ≤ d := by
    by_contra! hn
    obtain ⟨T, ht, he⟩ := exists_subset_card_eq hn
    have hle : ∑ _x ∈ T, (1 : ℕ) ≤ ∑ x ∈ T, a x :=
      sum_le_sum fun x hx => (mem_filter.mp (ht hx)).2
    have hh := hle.trans (local_bound T he.le)
    simp [he] at hh
  have he : ∑ x ∈ P, a x = ∑ x, a x := by
    refine sum_subset (subset_univ P) fun x hx hn => ?_
    exact Nat.eq_zero_of_not_pos fun hpos => hn (mem_filter.mpr ⟨hx, hpos⟩)
  exact he ▸ local_bound P (hs.trans (Nat.le_succ _))

variable {R : Type*} [Zero R] (coeff : (α → ℕ) → R)

/-- Coefficients may take values in an arbitrary pointed space. -/
theorem coefficient_bound (h : ∀ i a, d < ∑ x ∈ S i, a x → coeff a = 0)
    (a : α → ℕ) (ha : coeff a ≠ 0) : ∑ x, a x ≤ d :=
  degree_budget S cover a fun i => le_of_not_gt fun hgt => ha (h i a hgt)

/-- All coefficients of total degree above the local limit vanish. -/
theorem zero_above_bound (h : ∀ i a, d < ∑ x ∈ S i, a x → coeff a = 0)
    (a : α → ℕ) (ha : d < ∑ x, a x) : coeff a = 0 := by
  by_contra hn
  exact ha.not_ge (coefficient_bound S cover coeff h a hn)

end IntegerDegrees
end GoldbachCircleToolkit.SparseRankWitness
