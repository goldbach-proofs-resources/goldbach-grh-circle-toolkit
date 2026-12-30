/-
Prove algebraic independence from evaluated derivations in characteristic three and detect linear independence by a minor.
Main results include DerivationRank.indep, DerivationRank.minor.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace DerivationRank
open MvPolynomial

theorem cube {k σ : Type} [Field k] [IsAlgClosed k] [CharP k 3]
    (P : MvPolynomial σ k) (hp : ∀ i, MvPolynomial.pderiv i P = 0) :
    ∃ Q : MvPolynomial σ k, P = Q^3 := by
  classical
  have hdiv (d : σ →₀ ℕ) (hd : d ∈ P.support) (i : σ) : 3 ∣ d i := by
    by_cases hi : d i = 0
    · rw [hi]
      exact dvd_zero _
    let m := d - Finsupp.single i 1
    have hm : m + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    have hmi : (m i).succ = d i := by
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
        congrArg (fun f : σ →₀ ℕ => f i) hm
    have hc := coeff_pderiv (i := i) P m
    rw [hp i, hm, ← Nat.cast_succ, hmi] at hc
    have hzero : (0 : MvPolynomial σ k).coeff m = 0 := by simp
    rw [hzero] at hc
    exact (CharP.cast_eq_zero_iff k 3 _).mp
      ((mul_eq_zero.mp hc.symm).resolve_left (mem_support_iff.mp hd))
  let third (d : σ →₀ ℕ) := Finsupp.mapRange (fun n : ℕ => n / 3) (by rfl) d
  have hthird (d : σ →₀ ℕ) (hd : d ∈ P.support) : (3 : ℕ) • third d = d := by
    ext i
    simp only [third, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (hdiv d hd i)
  choose c hc using fun d : σ →₀ ℕ =>
    IsAlgClosed.exists_pow_nat_eq (P.coeff d) (show 0 < 3 by decide)
  refine ⟨∑ d ∈ P.support, monomial (third d) (c d), ?_⟩
  rw [sum_pow_char]
  refine (MvPolynomial.as_sum P).trans (Finset.sum_congr rfl ?_)
  intro d hd
  rw [monomial_pow, hc, hthird d hd]

end DerivationRank
end

section
namespace DerivationRank

open MvPolynomial

theorem chain {k σ R : Type} [Field k] [Fintype σ] [CommRing R] [Algebra k R]
    (D : R →ₗ[k] R) (hd : ∀ x y, D (x*y) = D x*y + x*D y)
    (f : σ → R) (P : MvPolynomial σ k) :
    D (aeval f P) = ∑ j, D (f j) * aeval f (pderiv j P) := by
  classical
  have h1 : D 1 = 0 := by
    have h := hd 1 1
    rw [one_mul, mul_one, one_mul] at h
    exact (add_eq_left.mp h.symm)
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, h1]
    simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P i hP =>
    rw [map_mul, aeval_X, hd, hP, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib,
      mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      rw [pderiv_X_of_ne hj.symm, map_zero, mul_zero, mul_zero]
    · simp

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

end DerivationRank
end

section
namespace DerivationRank

theorem cancel {k ι σ R : Type} [Field k] [Fintype ι] [Fintype σ] [CommRing R]
    [IsDomain R] [Algebra k R] (ev : R →ₐ[k] k) (A : ι → σ → R)
    (hs : Function.Surjective (fun x : ι → k => fun j : σ => ∑ i, x i * ev (A i j)))
    (v : σ → R) (hv : ∀ i, ∑ j, A i j * v j = 0) : ∀ j, v j = 0 := by
  classical
  choose x hx using fun j : σ => hs ((1 : Matrix σ σ k) j)
  let B : Matrix σ ι R := Matrix.of fun j i => algebraMap k R (x j i)
  let M : Matrix ι σ R := Matrix.of A
  have he : ev.mapMatrix (B * M) = 1 := by
    ext i j
    change ev ((B * M) i j) = _
    rw [Matrix.mul_apply, map_sum]
    simp only [B, M, Matrix.of_apply, map_mul, AlgHom.commutes]
    exact congrFun (hx i) j
  have hdet : (B * M).det ≠ 0 := by
    have h := ev.map_det (B * M)
    rw [he, Matrix.det_one] at h
    intro hz
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hmv : M.mulVec v = 0 := funext hv
  have hzero : v = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact fun j => congrFun hzero j

end DerivationRank
end

section
namespace DerivationRank
open MvPolynomial

/-- A full evaluated Jacobian excludes relations, including purely inseparable ones. -/
theorem indep {k ι σ R : Type} [Field k] [IsAlgClosed k] [CharP k 3] [Fintype ι]
    [Fintype σ] [CommRing R] [IsDomain R] [Algebra k R]
    (ev : R →ₐ[k] k) (D : ι → R →ₗ[k] R)
    (hd : ∀ i x y, D i (x*y) = D i x*y + x*D i y) (f : σ → R)
    (hs : Function.Surjective (fun x : ι → k => fun j : σ => ∑ i, x i * ev (D i (f j)))) :
    AlgebraicIndependent k f := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P hP
  by_contra hne
  obtain ⟨p, ⟨hp, hp0⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : MvPolynomial σ k => aeval f p = 0 ∧ p ≠ 0)
    totalDegree ⟨P, hP, hne⟩
  have hd0 : p.totalDegree ≠ 0 := by
    intro hh
    have heq := totalDegree_eq_zero_iff_eq_C.mp hh
    have he : algebraMap k R (p.coeff 0) = 0 := by
      simpa only [aeval_C] using (congrArg (aeval f) heq.symm).trans hp
    have hv := congrArg ev he
    rw [ev.commutes, map_zero ev, Algebra.algebraMap_self_apply] at hv
    exact hp0 (heq.trans (by rw [hv, map_zero]))
  have hz := cancel ev (fun i j => D i (f j)) hs (fun j => aeval f (pderiv j p))
    (fun i => (chain _ (hd i) f p).symm.trans (by rw [hp, map_zero]))
  have hz' (j : σ) : pderiv j p = 0 := by
    by_contra hn
    have hl := smaller p j hn
    exact hl.not_ge (hmin ⟨hz j, hn⟩ hl.le)
  obtain ⟨q, hq⟩ := cube p hz'
  have hq0 : q ≠ 0 := by
    intro he
    apply hp0
    rw [hq, he, zero_pow (by decide : (3:ℕ) ≠ 0)]
  have hqev : aeval f q = 0 := by
    rw [hq, map_pow] at hp
    exact eq_zero_of_pow_eq_zero hp
  have ht : q.totalDegree < p.totalDegree := by
    have hdeg : p.totalDegree = q.totalDegree + q.totalDegree + q.totalDegree := by
      rw [hq, pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero 2 hq0) hq0, pow_two,
        totalDegree_mul_of_isDomain hq0 hq0]
    omega
  exact ht.not_ge (hmin ⟨hqev,hq0⟩ ht.le)

end DerivationRank
end

section
namespace DerivationRank
open MvPolynomial

theorem minor {k I : Type} [Field k] [Fintype I] (a e : ℕ)
    (F : (Fin a → k) →ₗ[k] (I → k)) (hr : e ≤ Module.finrank k (LinearMap.range F)) :
    ∃ P : MvPolynomial (Fin e × Fin a) k, (∃ x, MvPolynomial.eval x P ≠ 0) ∧
      ∀ U : Fin e → Fin a → k, MvPolynomial.eval (fun p => U p.1 p.2) P ≠ 0 →
        LinearIndependent k (fun i => F (U i)) := by
  classical
  let b := Module.finBasis k (LinearMap.range F)
  let read : LinearMap.range F →ₗ[k] (Fin e → k) :=
    LinearMap.pi fun i => b.coord (Fin.castLE hr i)
  let R := read.comp F.rangeRestrict
  let B := Pi.basisFun k (Fin a)
  let M : Matrix (Fin e) (Fin e) (MvPolynomial (Fin e × Fin a) k) :=
    Matrix.of fun i j => ∑ l : Fin a, X (i,l) * C (R (B l) j)
  let mat := fun U : Fin e → Fin a → k => Matrix.of fun i j => R (U i) j
  have he (U : Fin e → Fin a → k) :
      eval (fun p => U p.1 p.2) M.det = (mat U).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval (fun p => U p.1 p.2) (∑ l : Fin a, X (i,l) * C (R (B l) j)) =
      R (U i) j
    have hb : ∑ l : Fin a, U i l • B l = U i := by
      simpa only [B,Pi.basisFun_repr] using B.sum_repr (U i)
    have h := congrArg (fun v => R v j) hb
    simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using h
  refine ⟨M.det,?_,?_⟩
  · have hpre (i : Fin e) : ∃ u, F.rangeRestrict u = b (Fin.castLE hr i) := by
      obtain ⟨u,hu⟩ := (b (Fin.castLE hr i)).property
      exact ⟨u,Subtype.ext hu⟩
    choose U hU using hpre
    have h1 : mat U = 1 := by
      ext i j
      change (b.coord (Fin.castLE hr j)) (F.rangeRestrict (U i)) = _
      rw [hU, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply]
      simp [Fin.ext_iff]
    refine ⟨fun p => U p.1 p.2, ?_⟩
    rw [he U, h1, Matrix.det_one]
    exact one_ne_zero
  · intro U hU
    rw [he U] at hU
    have hli : LinearIndependent k (fun i => F.rangeRestrict (U i)) :=
      LinearIndependent.of_comp read (Matrix.linearIndependent_rows_of_det_ne_zero hU)
    exact hli.map' (LinearMap.range F).subtype (Submodule.ker_subtype _)

end DerivationRank
end

end GoldbachCircleToolkit
