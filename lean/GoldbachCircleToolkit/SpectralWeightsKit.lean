/-
Prescribe scalar actions on generalized eigenspaces and transport them across compatible bilinear maps.
Main results include SpectralWeights.iSup_eq_top_of_split, SpectralWeights.generalized_induction, SpectralWeights.existsUnique_weight, SpectralWeights.map_bilinear.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
/-
Scalar operators on generalized eigenspaces.

existsUnique_weight works over a splitting field for a single endomorphism.
map_bilinear handles a compatible product between three spaces, even in
infinite dimension. Original generalization of the contributors' primary
decomposition and bilinear compatibility proofs.
-/

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.Abel

namespace GoldbachCircleToolkit.SpectralWeights

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A split characteristic polynomial suffices for primary decomposition. -/
theorem iSup_eq_top_of_split (f : Module.End k V) (hs : f.charpoly.Splits) :
    iSup f.maxGenEigenspace = ⊤ := by
  classical
  have hdim (s : Finset k) : Module.finrank k ↥(s.sup f.maxGenEigenspace) =
      ∑ a ∈ s, f.charpoly.roots.count a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hd : Disjoint (f.maxGenEigenspace a) (s.sup f.maxGenEigenspace) := by
        rw [Finset.sup_eq_iSup]
        exact f.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set k)) ha
      rw [Finset.sup_insert, Finset.sum_insert ha, ← ih, Polynomial.count_roots,
        ← LinearMap.finrank_maxGenEigenspace_eq,
        ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]
  have htop : f.charpoly.roots.toFinset.sup f.maxGenEigenspace = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Multiset.toFinset_sum_count_eq, ← hs.natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  exact top_unique (htop.symm.le.trans (Finset.sup_le fun a _ => le_iSup _ a))

/-- Additive induction on a primary decomposition, with no scalar-closure
requirement on the predicate. -/
theorem generalized_induction (F : Module.End k V) (hs : F.charpoly.Splits)
    (P : V → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hg : ∀ a : k, ∀ x ∈ (Module.End.maxGenEigenspace F) a, P x) : ∀ x, P x := by
  intro x
  have hx : x ∈ iSup (Module.End.maxGenEigenspace F) := by
    rw [iSup_eq_top_of_split F hs]
    exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := P) hx hg hz ha

/-- An arbitrary scalar function prescribes a unique operator acting by
that scalar on each entire primary summand, including the nilpotent part. -/
theorem existsUnique_weight (F : Module.End k V) (hs : F.charpoly.Splits) (l : k → k) :
    ∃! D : V →ₗ[k] V, ∀ a : k, ∀ x ∈ (Module.End.maxGenEigenspace F) a, D x = l a • x := by
  classical
  let E := (Module.End.maxGenEigenspace F)
  have h : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E).mpr
      ⟨Module.End.independent_maxGenEigenspace F, iSup_eq_top_of_split F hs⟩
  let D := (DirectSum.toModule k k V (fun a => l a • (E a).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm.toLinearMap
  have hD : ∀ a : k, ∀ x ∈ F.maxGenEigenspace a, D x = l a • x := by
    intro a x hx
    let z := DirectSum.lof k k (fun i => ↥(E i)) a ⟨x, hx⟩
    have hz : DirectSum.coeLinearMap E z = x := DirectSum.coeLinearMap_lof E a ⟨x, hx⟩
    have hz' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm x = z := by
      rw [← hz]
      exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm_apply_apply z
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, hz']
    exact DirectSum.toModule_lof k (M := fun i => ↥(E i)) (φ := fun i => l i • (E i).subtype) a ⟨x, hx⟩
  refine ⟨D,hD,?_⟩
  intro D' hD'
  apply LinearMap.ext
  exact generalized_induction F hs (fun x => D' x = D x)
    (by simp) (fun x y hx hy => by rw [map_add,map_add,hx,hy])
    (fun a x hx => (hD' a x hx).trans (hD a x hx).symm)

section Bilinear
variable {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

/-- Generalized weights multiply under a compatible bilinear map.
No splitting, dimension or invertibility hypothesis is needed here. -/
theorem map_bilinear (F : Module.End k A) (G : Module.End k B) (H : Module.End k C)
    (m : A →ₗ[k] B →ₗ[k] C) (h : ∀ x y, H (m x y) = m (F x) (G y))
    {a b : k} {x : A} {y : B} (hx : x ∈ F.maxGenEigenspace a)
    (hy : y ∈ G.maxGenEigenspace b) : m x y ∈ H.maxGenEigenspace (a*b) := by
  let D := F - a • (1 : Module.End k A)
  let E := G - b • (1 : Module.End k B)
  let T := H - (a*b) • (1 : Module.End k C)
  let S := H.maxGenEigenspace (a*b)
  have hback (u : C) (hu : T u ∈ S) : u ∈ S := by
    obtain ⟨l,hl⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    exact ⟨l+1,by rw [pow_succ,mul_apply_eq_comp]; exact hl⟩
  have hid (u : A) (v : B) :
      T (m u v) = m (D u) (E v) + b • m (D u) v + a • m u (E v) := by
    change H (m u v) - (a*b) • m u v = m (F u - a • u) (G v - b • v) +
      b • m (F u - a • u) v + a • m u (G v - b • v)
    simp only [h,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_sub,smul_smul,mul_comm b a]
    abel
  obtain ⟨i,hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨j,hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  clear hx hy
  change (D ^ i) x = 0 at hi
  change (E ^ j) y = 0 at hj
  change m x y ∈ S
  induction i generalizing x j y with
  | zero =>
    simp only [pow_zero,one_apply_eq_self] at hi
    simp [hi]
  | succ i ih =>
    have hi' : (D ^ i) (D x) = 0 := by
      rw [pow_succ, mul_apply_eq_comp] at hi
      exact hi
    induction j generalizing y with
    | zero =>
      simp only [pow_zero,one_apply_eq_self] at hj
      simp [hj]
    | succ j jh =>
      have hj' : (E ^ j) (E y) = 0 := by
        rw [pow_succ, mul_apply_eq_comp] at hj
        exact hj
      apply hback
      rw [hid]
      exact S.add_mem (S.add_mem (ih j hi' hj')
        (S.smul_mem b (ih (j+1) hi' hj))) (S.smul_mem a (jh hj'))

end Bilinear
end GoldbachCircleToolkit.SpectralWeights
