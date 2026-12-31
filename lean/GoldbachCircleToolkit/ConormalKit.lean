/-
Obtain a principal relation ideal from a common conormal line over an algebraically closed field.
Main results include ConormalLine.conormal.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace ConormalLine
open MvPolynomial
theorem smaller {k σ : Type} [Field k] (P : MvPolynomial σ k) (j : σ)
    (h : pderiv j P ≠ 0) : (pderiv j P).totalDegree < P.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s => s.sum fun _ e => e)
  have hm' : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hdeg := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hdeg
  rw [totalDegree, he]
  exact hdeg

/-- A minimal relation is irreducible, and its nonzero partials do not vanish
    on the point. -/
theorem minRel {k K σ : Type} [Field k] [Field K] [Algebra k K] (β : σ → K)
    (hn : ¬ AlgebraicIndependent k β) :
    ∃ P : MvPolynomial σ k, Irreducible P ∧ aeval β P = 0 ∧
      ∀ j, pderiv j P ≠ 0 → aeval β (pderiv j P) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, ⟨hz, hp⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : MvPolynomial σ k => aeval β p = 0 ∧ p ≠ 0) totalDegree hn
  have hu (A : MvPolynomial σ k) (ha : A ≠ 0) (hd : A.totalDegree = 0) : IsUnit A := by
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    apply isUnit_iff_eq_C_of_isReduced.mpr
    refine ⟨_, isUnit_iff_ne_zero.mpr ?_, he⟩
    intro hc
    exact ha (he.trans (by rw [hc, map_zero]))
  refine ⟨P, ⟨fun h => (h.map (aeval β)).ne_zero hz, ?_⟩, hz, ?_⟩
  · intro A B he
    have ha : A ≠ 0 := left_ne_zero_of_mul (he ▸ hp : A * B ≠ 0)
    have hb : B ≠ 0 := right_ne_zero_of_mul (he ▸ hp : A * B ≠ 0)
    have he' : P.totalDegree = A.totalDegree + B.totalDegree :=
      (congrArg totalDegree he).trans (totalDegree_mul_of_isDomain ha hb)
    rw [he, map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · have := hmin ⟨h, ha⟩ (by omega)
      exact .inr (hu B hb (by omega))
    · have := hmin ⟨h, hb⟩ (by omega)
      exact .inl (hu A ha (by omega))
  · intro i hi he
    have hl := smaller P i hi
    exact hl.not_ge (hmin ⟨he, hi⟩ hl.le)

end ConormalLine
end

section
namespace ConormalLine
open MvPolynomial

theorem nonzero_partial {k σ : Type} [Field k] [IsAlgClosed k]
    (P : MvPolynomial σ k) (hi : Irreducible P) :
    ∃ j, MvPolynomial.pderiv j P ≠ 0 := by
  classical
  by_contra! hp
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hdiv (d : σ →₀ ℕ) (hd : d ∈ P.support) (i : σ) : p ∣ d i := by
    by_cases hz : d i = 0
    · rw [hz]
      exact dvd_zero _
    let m := d - Finsupp.single i 1
    have hm : m + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz))
    have hmi : (m i).succ = d i := by
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
        congrArg (fun f : σ →₀ ℕ => f i) hm
    have hc := coeff_pderiv (i := i) P m
    rw [hp i, hm, ← Nat.cast_succ, hmi] at hc
    have hzero : (0 : MvPolynomial σ k).coeff m = 0 := by simp
    rw [hzero] at hc
    exact (CharP.cast_eq_zero_iff k p _).mp
      ((mul_eq_zero.mp hc.symm).resolve_left (mem_support_iff.mp hd))
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · let _ : Fact p.Prime := ⟨hprime⟩
    let reduce (d : σ →₀ ℕ) := Finsupp.mapRange (fun n : ℕ => n / p) (by simp) d
    have hreduce (d : σ →₀ ℕ) (hd : d ∈ P.support) : p • reduce d = d := by
      ext i
      simp only [reduce, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hdiv d hd i)
    choose c hc using fun d : σ →₀ ℕ =>
      IsAlgClosed.exists_pow_nat_eq (P.coeff d) hprime.pos
    let Q := ∑ d ∈ P.support, monomial (reduce d) (c d)
    have he : P = Q^p := by
      unfold Q
      rw [sum_pow_char]
      refine (MvPolynomial.as_sum P).trans (Finset.sum_congr rfl ?_)
      intro d hd
      rw [monomial_pow, hc, hreduce d hd]
    have hsplit : P = Q * (Q * Q^(p-2)) := by
      rw [he, ← pow_succ', ← pow_succ', show p-2+1+1 = p by have := hprime.two_le; omega]
    have hu : IsUnit Q := (hi.isUnit_or_isUnit hsplit).elim id
      (fun h => (IsUnit.mul_iff.mp h).1)
    exact hi.not_isUnit (he.symm ▸ hu.pow p)
  · have he : P = C (P.coeff 0) := by
      apply MvPolynomial.ext
      intro d
      rw [coeff_C]
      by_cases hd : d = 0
      · simp [hd]
      · rw [ite_eq_right (Ne.symm hd)]
        by_contra hne
        apply hd
        ext i
        simpa using hdiv d (mem_support_iff.mpr hne) i
    have hn : P.coeff 0 ≠ 0 := fun h => hi.ne_zero (he.trans (C_eq_zero.mpr h))
    apply hi.not_isUnit
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hn).map C

end ConormalLine
end

section
namespace ConormalLine
open MvPolynomial

/-- A nonzero coordinate of the normal detects a transcendence basis within
    the chosen coordinates. -/
theorem omitCoord {k K σ : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (β h : σ → K) (j : σ) (hj : h j ≠ 0)
    (normal : ∀ P : MvPolynomial σ k, aeval β P = 0 →
      ∃ a : K, (fun i => aeval β (pderiv i P)) = a • h) :
    AlgebraicIndependent k (fun i : {a // a ≠ j} => β i) := by
  classical
  by_contra hn
  obtain ⟨P, hi, hp, hmin⟩ := minRel _ hn
  let f := @Subtype.val σ (fun i => i ≠ j)
  have hz : aeval β (rename f P) = 0 := by rw [aeval_rename]; exact hp
  obtain ⟨a, ha⟩ := normal _ hz
  have hj' : j ∉ (rename f P).vars := by
    intro hh
    obtain ⟨i, _, hi'⟩ := Finset.mem_image.mp (vars_rename f P hh)
    exact i.property hi'
  have h0 := congrFun ha j
  change aeval β (pderiv j (rename f P)) = a * h j at h0
  rw [pderiv_eq_zero_of_notMem_vars hj', map_zero] at h0
  have ha0 := (mul_eq_zero.mp h0.symm).resolve_right hj
  obtain ⟨i, hi'⟩ := nonzero_partial P hi
  apply hmin i hi'
  have he := congrFun ha (f i)
  change aeval β (pderiv (f i) (rename f P)) = a * h (f i) at he
  rw [pderiv_rename (show Function.Injective f from Subtype.val_injective),
    aeval_rename, ha0, zero_mul] at he
  exact he

end ConormalLine
end

section
namespace ConormalLine

open Polynomial

private theorem principal_univ {R K : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [Field K] (φ : R[X] →+* K) (hinj : Function.Injective (φ.comp C))
    (P Q : R[X]) (hi : Irreducible P) (hp : φ P = 0) (hq : φ Q = 0) : P ∣ Q := by
  have hdeg : P.natDegree ≠ 0 := by
    intro h
    have he := eq_C_of_natDegree_eq_zero h
    have hz : P.coeff 0 = 0 := by
      apply hinj
      rw [RingHom.comp_apply, ← he, hp, map_zero]
    exact hi.ne_zero (by rw [he, hz, C_0])
  have hprim := hi.isPrimitive hdeg
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let ψ : (FractionRing R)[X] →+* K :=
    eval₂RingHom (IsFractionRing.lift hinj) (φ X)
  have hcomp : ψ.comp (Polynomial.mapRingHom ι) = φ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ (IsFractionRing.lift hinj) (φ X) ((C a).map ι) = φ (C a)
      rw [map_C, eval₂_C]
      exact IsFractionRing.lift_algebraMap (K := FractionRing R) hinj a
    · simp [ψ]
  have heval (T : R[X]) : ψ (T.map ι) = φ T := DFunLike.congr_fun hcomp T
  have hi' : Irreducible (P.map ι) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).mp hi
  apply (hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing R)).mpr
  refine (hi'.isCoprime_or_dvd (Q.map ι)).resolve_left ?_
  intro hc
  have hc' := hc.map ψ
  rw [heval, heval, hp, hq] at hc'
  exact not_isCoprime_zero_zero hc'

theorem principal {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]
    (β : σ → K) (j : σ)
    (hind : AlgebraicIndependent k (fun i : {a // a ≠ j} => β i))
    (P : MvPolynomial σ k) (hi : Irreducible P) (hz : MvPolynomial.aeval β P = 0) :
    ∀ Q : MvPolynomial σ k, MvPolynomial.aeval β Q = 0 ↔ P ∣ Q := by
  classical
  let τ := {a : σ // a ≠ j}
  let e := (MvPolynomial.optionEquivLeft k τ).symm.trans
    (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe j))
  let φ : (MvPolynomial τ k)[X] →+* K :=
    (MvPolynomial.aeval β).toRingHom.comp e.toRingEquiv.toRingHom
  have hφ (T : MvPolynomial σ k) : φ (e.symm T) = MvPolynomial.aeval β T := by
    change MvPolynomial.aeval β (e (e.symm T)) = _
    rw [AlgEquiv.apply_symm_apply]
  have he : φ.comp C = (MvPolynomial.aeval (R := k) (fun i : τ => β i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change MvPolynomial.aeval β (e (C (MvPolynomial.C x))) =
        MvPolynomial.aeval (fun i : τ => β i) (MvPolynomial.C x)
      simp [e, MvPolynomial.renameEquiv_apply]
    · intro i
      change MvPolynomial.aeval β (e (C (MvPolynomial.X i))) =
        MvPolynomial.aeval (fun i : τ => β i) (MvPolynomial.X i)
      simp [e, MvPolynomial.renameEquiv_apply]
      rfl
  have hinj : Function.Injective (φ.comp C) := by
    rw [he]
    exact algebraicIndependent_iff_injective_aeval.mp hind
  intro Q
  constructor
  · intro hq
    have hdiv := principal_univ φ hinj (e.symm P) (e.symm Q)
      ((MulEquiv.irreducible_iff e.symm).mpr hi) ((hφ P).trans hz) ((hφ Q).trans hq)
    simpa using map_dvd e hdiv
  · rintro ⟨T, rfl⟩
    rw [map_mul, hz, zero_mul]

end ConormalLine
end

section
namespace ConormalLine
open MvPolynomial

theorem hom {k K σ : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Fintype σ]
    (β : σ → K) (P : MvPolynomial σ k) (hp : Irreducible P)
    (hker : ∀ Q : MvPolynomial σ k, MvPolynomial.aeval β Q = 0 ↔ P ∣ Q)
    (hT : ∀ z : k, z ≠ 0 → ∃ T : K ≃ₐ[k] K, ∀ j, T (β j) = algebraMap k K z * β j) :
    ∃ d : ℕ, 0 < d ∧ ∀ s ∈ P.support, (∑ i, s i) = d := by
  classical
  have hP : aeval β P = 0 := (hker P).mpr dvd_rfl
  have hscale (z : k) (hz : z ≠ 0) : aeval (z • β) P = 0 := by
    obtain ⟨T, ht⟩ := hT z hz
    have he : z • β = fun j => T.toAlgHom (β j) := by
      funext j
      rw [Pi.smul_apply, Algebra.smul_def]
      exact (ht j).symm
    rw [he, ← comp_aeval_apply, hP, map_zero]
  let a := fun i => aeval β (homogeneousComponent i P)
  let F : Polynomial K := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (a i) * Polynomial.X ^ i
  have hF : F = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi := (Set.finite_singleton (0 : k)).infinite_compl.image
      (FaithfulSMul.algebraMap_injective k K).injOn
    apply hi.mono
    rintro _ ⟨z, hz, rfl⟩
    change F.eval (algebraMap k K z) = Polynomial.eval _ 0
    rw [Polynomial.eval_zero, ← hscale z hz]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i _
    rw [(homogeneousComponent_isHomogeneous i P).aeval_smul, Algebra.smul_def, map_pow,
      mul_comm]
  have hpos : 0 < P.totalDegree := by
    by_contra! h0
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    have hc : P.coeff 0 ≠ 0 := fun h => hp.ne_zero (he.trans (by rw [h, map_zero]))
    exact hp.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := σ)))
  refine ⟨P.totalDegree, hpos, ?_⟩
  intro s hs
  have hle : s.degree ≤ P.totalDegree := le_totalDegree hs
  have hmem : s.degree ∈ Finset.range (P.totalDegree+1) := Finset.mem_range.mpr (by omega)
  have hz : a s.degree = 0 := by
    have ht := congrArg (fun p : Polynomial K => p.coeff s.degree) hF
    simpa only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, hmem, ite_true, Polynomial.coeff_zero] using ht
  have hdiv := (hker (homogeneousComponent s.degree P)).mp hz
  have hn : homogeneousComponent s.degree P ≠ 0 := by
    intro h
    have hcs := coeff_homogeneousComponent s.degree P s
    simp [h] at hcs
    exact (mem_support_iff.mp hs) hcs.symm
  have hge := totalDegree_le_of_dvd_of_isDomain hdiv hn
  rw [(homogeneousComponent_isHomogeneous s.degree P).totalDegree hn] at hge
  rw [← Finsupp.degree_eq_sum]
  exact le_antisymm hle hge

end ConormalLine
end

namespace ConormalLine
open MvPolynomial

/-- Over an algebraically closed base field in any characteristic, if the
    gradients of the relations span at most a prescribed line and the point
    has a nontrivial relation, the ideal of relations is a hypersurface.
    The chosen equation has nonzero gradient at the point. -/
theorem conormal {k K σ : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype σ] (β h : σ → K) (hh : h ≠ 0) (hn : ¬ AlgebraicIndependent k β)
    (normal : ∀ P : MvPolynomial σ k, aeval β P = 0 →
      ∃ a : K, (fun i => aeval β (pderiv i P)) = a • h) :
    ∃ (P : MvPolynomial σ k) (a : K), Irreducible P ∧ a ≠ 0 ∧
      (∀ Q : MvPolynomial σ k, aeval β Q = 0 ↔ P ∣ Q) ∧
      ∀ i, aeval β (pderiv i P) = a * h i := by
  obtain ⟨j, hj⟩ : ∃ j, h j ≠ 0 := Function.ne_iff.mp hh
  have hind := omitCoord β h j hj normal
  obtain ⟨P, hi, hz, hmin⟩ := minRel β hn
  obtain ⟨a, ha⟩ := normal P hz
  refine ⟨P, a, hi, ?_, principal β j hind P hi hz, fun i => congrFun ha i⟩
  obtain ⟨i, ht⟩ := nonzero_partial P hi
  intro e
  exact hmin i ht ((congrFun ha i).trans (by rw [e, zero_smul]; rfl))

end ConormalLine

end GoldbachCircleToolkit
