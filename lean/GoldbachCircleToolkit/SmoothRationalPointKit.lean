/-
Adapted from the étale chart argument in Seppoint.lean by @allezgavin,
CGandGameEngineLearner/goldbach-proofs at 8da417e064d05aa38dbf0e282fa3ea8b1eb7dc27
(merge train #15613). The source has no file-specific notice. The changes allow different universes
and localization inside a smooth chart and add the density and evaluation results.

Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Rational points near smooth primes

Over a separably closed field every Zariski neighbourhood of a smooth prime
on an affine scheme of finite presentation contains a rational point.
The basic-open form, `exists_point_avoiding`, takes an element outside the
prime and finds an evaluation that keeps it nonzero.

The ring need only be smooth at the chosen prime. An étale chart is open
over affine space. A rational point of its image lifts because the field
is separably closed. Localization lets us impose an additional nonvanishing
constraint before applying this argument.
-/

namespace GoldbachCircleToolkit.SmoothRationalPointKit

universe u v

private theorem rational_fiber (L B : Type u) (T : Type v) [Field L] [IsSepClosed L]
    [CommRing B] [Algebra L B] [CommRing T] [Algebra L T] [Algebra B T]
    [IsScalarTower L B T] [Algebra.Etale B T] (x : B →ₐ[L] L)
    (q : Ideal T) [q.IsPrime] (hq : q.under B = RingHom.ker x) :
    Nonempty (T →ₐ[L] L) := by
  let : Algebra B L := x.toAlgebra
  have : IsScalarTower L B L := IsScalarTower.of_algHom x
  have : IsScalarTower B L (T ⧸ q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    change algebraMap B (T ⧸ q) b = algebraMap L (T ⧸ q) (x b)
    rw [IsScalarTower.algebraMap_apply B T (T ⧸ q),
      IsScalarTower.algebraMap_apply L T (T ⧸ q),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    rw [IsScalarTower.algebraMap_apply L B T, ← map_sub]
    change b - algebraMap L B (x b) ∈ q.under B
    rw [hq, RingHom.mem_ker]
    simp
  let U := TensorProduct B L T
  let φ : U →ₐ[L] T ⧸ q := Algebra.TensorProduct.lift
    (Algebra.ofId L _) (IsScalarTower.toAlgHom B T _) (fun _ _ => Commute.all _ _)
  have : Nontrivial U := φ.domain_nontrivial
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial U))
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L U
  let η : T →ₐ[B] U := Algebra.TensorProduct.includeRight
  exact ⟨((Pi.evalAlgHom L (fun _ : PrimeSpectrum U => L) p).comp e.toAlgHom).comp
    (η.restrictScalars L)⟩

private theorem poly_point (L : Type u) (T : Type v) [Field L] [IsSepClosed L] (n : ℕ)
    [CommRing T] [Algebra L T] [Nontrivial T] [Algebra (MvPolynomial (Fin n) L) T]
    [IsScalarTower L (MvPolynomial (Fin n) L) T] [Algebra.Etale (MvPolynomial (Fin n) L) T] :
    Nonempty (T →ₐ[L] L) := by
  let B := MvPolynomial (Fin n) L
  have : Infinite L := by
    by_contra! H
    let := Fintype.ofFinite L
    have : IsAlgClosed L := inferInstance
    exact not_finite L
  have : Module.Flat B T := Algebra.Smooth.flat _ _
  let g := PrimeSpectrum.comap (algebraMap B T)
  have ho : IsOpenMap g := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  obtain ⟨y⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial T)
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hm, hsub⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (show g y ∈ g '' Set.univ from ⟨y, Set.mem_univ _, rfl⟩) (ho _ isOpen_univ)
  have hf : f ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen f (g y)).mp hm (h ▸ (g y).asIdeal.zero_mem)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → L, MvPolynomial.eval v f ≠ 0 := by
    by_contra! H
    exact hf (MvPolynomial.funext fun v => by rw [H, map_zero])
  let x : B →ₐ[L] L := MvPolynomial.aeval v
  let z : PrimeSpectrum B := ⟨RingHom.ker x, RingHom.ker_isPrime x⟩
  have hz : z ∈ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen]
    change f ∉ RingHom.ker x
    rw [RingHom.mem_ker]
    exact hv
  obtain ⟨q, _, hq⟩ := hsub hz
  exact rational_fiber L B T x q.asIdeal (congrArg PrimeSpectrum.asIdeal hq)

variable (L : Type u) {A : Type v} [Field L] [IsSepClosed L] [CommRing A] [Algebra L A]
    [Algebra.FinitePresentation L A]

/-- Given a prime smooth over the base and a function outside it, find a rational
point where the function stays nonzero. No assumption is made about other primes. -/
theorem exists_point_avoiding (p : Ideal A) [p.IsPrime] [Algebra.IsSmoothAt L p]
    (f : A) (hf : f ∉ p) : ∃ x : A →ₐ[L] L, x f ≠ 0 := by
  obtain ⟨s, hs, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := L) (p := p)
  let T := Localization.Away s
  let q := p.map (algebraMap A T)
  have hd := (Ideal.disjoint_powers_iff_notMem s (Ideal.IsPrime.isRadical
    (inferInstance : p.IsPrime))).mpr hs
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ p inferInstance hd
  have ha : algebraMap A T f ∉ q := by
    change f ∉ q.under A
    rwa [show q.under A = p from IsLocalization.under_map_of_isPrime_disjoint _ T
      (inferInstance : p.IsPrime) hd]
  let g := algebraMap A T f
  let U := Localization.Away g
  have hu : (q.map (algebraMap T U)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ q hq
      ((Ideal.disjoint_powers_iff_notMem g hq.isRadical).mpr ha)
  have : Nontrivial U := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨⟨_, hu⟩⟩
  have : Algebra.Etale (MvPolynomial (Fin n) L) U :=
    Algebra.Etale.comp (MvPolynomial (Fin n) L) T U
  obtain ⟨y⟩ := poly_point L U n
  refine ⟨(y.comp (IsScalarTower.toAlgHom L T U)).comp (IsScalarTower.toAlgHom L A T), ?_⟩
  exact ((IsLocalization.Away.algebraMap_isUnit (S := U) g).map y).ne_zero

/-- Every smooth prime is in the Zariski closure of the rational points. -/
theorem mem_closure_rational (p : PrimeSpectrum A) [Algebra.IsSmoothAt L p.asIdeal] :
    p ∈ closure (Set.range fun x : A →ₐ[L] L =>
      (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A)) := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  intro f hf
  by_contra h
  obtain ⟨x, hx⟩ := exists_point_avoiding L p.asIdeal f h
  exact hx ((PrimeSpectrum.mem_vanishingIdeal _ f).mp hf _ ⟨x, rfl⟩)


/-- Smooth algebras over arbitrary fields are reduced. The proof uses one chart
at a maximal ideal containing the annihilator of a putative nilpotent. -/
theorem reduced_of_smooth (k : Type u) (B : Type v) [Field k] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] : IsReduced B := by
  constructor
  intro f hf
  by_contra hne
  let I : Ideal B := Submodule.colon (⊥ : Ideal B) (Ideal.span {f} : Ideal B)
  have hI : I ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one]
    exact fun h => hne (by simpa using Ideal.mem_colon_span_singleton.mp h)
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨s, hs, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let T := Localization.Away s
  let R := MvPolynomial (Fin n) k
  let K := FractionRing R
  let U := TensorProduct R K T
  have : Module.Flat R T := Algebra.Smooth.flat _ _
  have : IsReduced U := Algebra.FormallyUnramified.isReduced_of_field K U
  let ι : T →ₐ[R] U := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  have he : algebraMap B T f = 0 :=
    hι (((hf.map (algebraMap B T)).map ι).eq_zero.trans (map_zero ι).symm)
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) T f).mp he
  have hm' : (m : B) ∈ p := hle (Ideal.mem_colon_span_singleton.mpr hm)
  exact Set.disjoint_left.mp
    ((Ideal.disjoint_powers_iff_notMem s hp.isPrime.isRadical).mpr hs) m.property hm'

section Global

variable (k : Type u) {B : Type v} [Field k] [IsSepClosed k] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B]

/-- Rational points are Zariski dense for a smooth algebra over a separably closed field. -/
theorem dense_rational :
    Dense (Set.range fun x : B →ₐ[k] k =>
      (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum B)) :=
  fun p => mem_closure_rational k p

/-- Evaluation at rational points separates functions, even on a disconnected algebra. -/
theorem eq_of_eval_eq {f g : B} (h : ∀ x : B →ₐ[k] k, x f = x g) : f = g := by
  have : IsReduced B := reduced_of_smooth k B
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro p hp
  have : p.IsPrime := hp
  by_contra he
  obtain ⟨x, hx⟩ := exists_point_avoiding k p (f - g) he
  exact hx (by rw [map_sub, h, sub_self])

/-- A single rational evaluation can keep a finite family of functions nonzero
exactly when their product is nonzero. -/
theorem exists_simultaneous_iff {ι : Type*} (s : Finset ι) (f : ι → B) :
    (∃ x : B →ₐ[k] k, ∀ i ∈ s, x (f i) ≠ 0) ↔ ∏ i ∈ s, f i ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ he
    exact Finset.prod_ne_zero_iff.mpr hx (by rw [← map_prod, he, map_zero])
  · intro h
    by_contra hn
    apply h
    apply eq_of_eval_eq k
    intro x
    by_contra he
    rw [map_prod, map_zero] at he
    exact hn ⟨x, Finset.prod_ne_zero_iff.mp he⟩

end Global

end GoldbachCircleToolkit.SmoothRationalPointKit
