/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: verified against the goldbach-proofs research desk (lemma L-goldbach-gas-nakayama-surj-lift).
-/

import Mathlib

/-!
# Lifting surjectivity along Jacobson-radical quotients

Let `A` be a commutative ring, `B` an `A`-algebra with `algebraMap A B` surjective, and suppose
`I = ker (algebraMap A B)` is contained in the Jacobson radical of `A`. For a finitely generated
`A`-module `M`, a `B`-linear surjection `(Fin r → B) → B ⊗ₜ[A] M` descends to an
`A`-linear surjection `(Fin r → A) → M` that is compatible with the original one under
`x ↦ 1 ⊗ₜ x`.

This is the standard reduce-modulo-a-Jacobson-radical-ideal-then-lift pattern; it is the algebraic
engine behind statements of the shape: surjectivity over the residue ring forces surjectivity
over the ring itself, for finitely generated modules.

## Main results

* `algEquivQuot`: `A ⧸ ker (algebraMap A B) ≃ₐ[A] B`.
* `tensorEquivQuot`: `B ⊗ₜ[A] M ≃ₗ[A] M ⧸ (I • ⊤)`.
* `tensorEquivQuot_tmul_one`: the transported equivalence sends `1 ⊗ₜ x` to the class of `x`.
* `eq_top_of_sup_eq_top`: Nakayama's lemma in the form used below.
* `exists_surjective_lift`: the lifting statement.

## Provenance

The proof was developed while attacking `L-goldbach-gas-nakayama-surj-lift` on the
goldbach-proofs research desk. The statement is independent of that task, so it belongs here.
-/

open TensorProduct

namespace GoldbachCircleToolkit.JacobsonSurjLift

/-- The quotient `A ⧸ RingHom.ker (algebraMap A B)` is `A`-algebra-isomorphic to `B`,
provided `algebraMap A B` is surjective. -/
noncomputable def algEquivQuot {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B)) :
    (A ⧸ RingHom.ker (algebraMap A B)) ≃ₐ[A] B :=
  Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj

/-- For a surjective `algebraMap A B`, the tensor product `B ⊗ₜ[A] M` is the quotient of `M`
by `I • ⊤`, where `I = RingHom.ker (algebraMap A B)`. -/
noncomputable def tensorEquivQuot {A B : Type} {M : Type} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M]
    (hsurj : Function.Surjective (algebraMap A B)) :
    TensorProduct A B M ≃ₗ[A] M ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M)) :=
  (TensorProduct.congr (algEquivQuot hsurj).symm.toLinearEquiv (LinearEquiv.refl A M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M _)

/-- The transported equivalence sends `1 ⊗ₜ x` to the class of `x`. -/
theorem tensorEquivQuot_tmul_one {A B : Type} {M : Type} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M]
    (hsurj : Function.Surjective (algebraMap A B)) (x : M) :
    tensorEquivQuot (M := M) hsurj ((1 : B) ⊗ₜ[A] x) = Submodule.Quotient.mk x := by
  have h1 : (algEquivQuot hsurj).symm (1 : B)
      = (1 : A ⧸ RingHom.ker (algebraMap A B)) := map_one _
  have hc : (TensorProduct.congr (algEquivQuot hsurj).symm.toLinearEquiv (LinearEquiv.refl A M))
      ((1 : B) ⊗ₜ[A] x) = (1 : A ⧸ RingHom.ker (algebraMap A B)) ⊗ₜ[A] x := by
    rw [TensorProduct.congr_tmul]
    simp only [LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply]
    rw [h1]
  rw [tensorEquivQuot, LinearEquiv.trans_apply, hc]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x

/-- Nakayama's lemma, in the form needed for the lifting statement: if `I` lies in the Jacobson
radical and `I • ⊤` together with `N` spans a finitely generated module, then `N` is
everything. -/
theorem eq_top_of_sup_eq_top {A : Type} {M : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A) (N : Submodule A M) (hI : I ≤ Ring.jacobson A)
    (hN : (I • (⊤ : Submodule A M)) ⊔ N = ⊤) :
    N = ⊤ := by
  have hmap : Submodule.map N.mkQ (I • (⊤ : Submodule A M))
      = I • (⊤ : Submodule A (M ⧸ N)) := by
    rw [Submodule.map_smul'']
    congr 1
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr N.mkQ_surjective
  have hsup' : N ⊔ I • (⊤ : Submodule A M) = ⊤ := by
    rw [sup_comm]; exact hN
  have htop : I • (⊤ : Submodule A (M ⧸ N)) = ⊤ := by
    rw [← hmap, Submodule.map_mkQ_eq_top]
    exact hsup'
  have hfin : Module.Finite A (M ⧸ N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  have hbot : (⊤ : Submodule A (M ⧸ N)) ≤ I • (⊤ : Submodule A (M ⧸ N)) := by
    rw [htop]
  have hzero : (⊤ : Submodule A (M ⧸ N)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ hfin.fg_top hbot hI
  rw [eq_top_iff]
  intro x _
  have hx : Submodule.Quotient.mk (p := N) x = 0 := by
    have hmem : Submodule.Quotient.mk (p := N) x ∈ (⊤ : Submodule A (M ⧸ N)) := Submodule.mem_top
    rw [hzero] at hmem
    simpa using hmem
  exact (Submodule.Quotient.mk_eq_zero N).mp hx

/-- **Main result.** A `B`-linear surjection out of a finite power of `B` into `B ⊗ₜ[A] M` can be
realised by an `A`-linear surjection out of the corresponding power of `A`, compatibly under
`x ↦ 1 ⊗ₜ x`. -/
theorem exists_surjective_lift {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B))
    (hJ : RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A))
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (r : ℕ) (uB : (Fin r → B) →ₗ[B] TensorProduct A B M)
    (huB : Function.Surjective uB) :
    ∃ u : (Fin r → A) →ₗ[A] M, Function.Surjective u ∧ ∀ i : Fin r,
      TensorProduct.tmul A (1 : B) (u (Pi.single i 1)) = uB (Pi.single i 1) := by
  classical
  set I : Ideal A := RingHom.ker (algebraMap A B) with hIdef
  have hI : I ≤ Ring.jacobson A := by simpa using hJ
  set φ : (Fin r → A) →ₗ[A] (Fin r → B) :=
    LinearMap.pi (fun i => (Algebra.linearMap A B).comp (LinearMap.proj i)) with hφ
  have hφ_apply : ∀ (x : Fin r → A) (i : Fin r), φ x i = algebraMap A B (x i) := by
    intro x i; simp [hφ]
  have hφ_single : ∀ (i : Fin r), φ (Pi.single i 1) = Pi.single i 1 := by
    intro i; funext j; rw [hφ_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  set Φ : (Fin r → A) →ₗ[A] TensorProduct A B M := uB.restrictScalars A ∘ₗ φ with hΦ
  have hΦ_single : ∀ (i : Fin r), Φ (Pi.single i 1) = uB (Pi.single i 1) := by
    intro i; simp [hΦ, hφ_single]
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨x, hx⟩ := huB y
    have : ∀ i, ∃ a : A, algebraMap A B a = x i := fun i => hsurj (x i)
    choose a ha using this
    refine ⟨a, ?_⟩
    simp only [hΦ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    have : φ a = x := funext ha
    rw [this, hx]
  set Ψ : (Fin r → A) →ₗ[A] M ⧸ (I • (⊤ : Submodule A M)) :=
    (tensorEquivQuot (M := M) hsurj).toLinearMap ∘ₗ Φ with hΨ
  have hΨ_surj : Function.Surjective Ψ := by
    intro y
    obtain ⟨z, hz⟩ := (tensorEquivQuot (M := M) hsurj).surjective y
    obtain ⟨x, hx⟩ := hΦ_surj z
    exact ⟨x, by simp [hΨ, hx, hz]⟩
  haveI : Module.Projective A (Fin r → A) := Module.Projective.of_basis (Pi.basisFun A (Fin r))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Submodule.mkQ (I • (⊤ : Submodule A M))) Ψ (Submodule.mkQ_surjective _)
  have hs_apply : ∀ x, Submodule.Quotient.mk (s x) = Ψ x := by
    intro x; have := LinearMap.congr_fun hs x; simpa [LinearMap.comp_apply] using this
  have hsup : (I • (⊤ : Submodule A M)) ⊔ s.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha⟩ := hΨ_surj (Submodule.Quotient.mk x)
    have h1 : x - s a ∈ (I • (⊤ : Submodule A M)) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have : Submodule.Quotient.mk (x - s a)
          = (I • (⊤ : Submodule A M)).mkQ (x - s a) := rfl
      rw [this, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, hs_apply, ha, sub_self]
    have h2 : s a ∈ s.range := LinearMap.mem_range.mpr ⟨a, rfl⟩
    have : x = (x - s a) + s a := by abel
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have hrange : s.range = ⊤ := eq_top_of_sup_eq_top I s.range hI hsup
  refine ⟨s, ?_, ?_⟩
  · exact LinearMap.range_eq_top.mp hrange
  · intro i
    apply (tensorEquivQuot (M := M) hsurj).injective
    rw [tensorEquivQuot_tmul_one, hs_apply, hΨ, ← hΦ_single]
    rfl

end GoldbachCircleToolkit.JacobsonSurjLift
