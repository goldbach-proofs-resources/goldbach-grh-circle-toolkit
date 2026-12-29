/-
Interpolate polynomial slices away from a hypersurface and glue polynomial representatives on a principal open set.
Main results include OpenInterpolation.grid, OpenInterpolation.patch, OpenInterpolation.glue.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext

namespace GoldbachCircleToolkit
section
namespace OpenInterpolation

theorem grid {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]
    (D : MvPolynomial ι K) (b : ι → K) (hb : MvPolynomial.eval b D ≠ 0)
    (i : ι) (N : ℕ) :
    ∃ (a : Fin (N+1) → K) (L : Fin (N+1) → MvPolynomial ι K),
      (∀ j, MvPolynomial.eval (Function.update b i (a j)) D ≠ 0) ∧
      ∀ (p : Polynomial K), p.natDegree ≤ N → ∀ x : ι → K,
        p.eval (x i) = ∑ j, (MvPolynomial.eval x (L j)) * p.eval (a j) := by
  classical
  let y := Function.update (Polynomial.C ∘ b) i Polynomial.X
  let q := MvPolynomial.eval₂ Polynomial.C y D
  have hq (z : K) : q.eval z = MvPolynomial.eval (Function.update b i z) D := by
    change Polynomial.evalRingHom z (MvPolynomial.eval₂ Polynomial.C y D) = _
    have hC : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id K := by
      ext x
      simp
    have hy : Polynomial.evalRingHom z ∘ y = Function.update b i z := by
      funext j
      by_cases h : j = i
      · subst j
        simp [y]
      · simp [y, Function.update_of_ne h]
    rw [MvPolynomial.eval₂_comp_left, hC, hy, MvPolynomial.eval₂_id]
  have hn : q ≠ 0 := by
    intro h
    have he := hq (b i)
    rw [h, Polynomial.eval_zero, Function.update_eq_self] at he
    exact hb he.symm
  let E := Set.Infinite.natEmbedding _ (Polynomial.finite_setOfPred_isRoot hn).infinite_compl
  let a (j : Fin (N+1)) : K := (E j.val).val
  have ha : Function.Injective a := by
    intro j l h
    exact Fin.ext (E.injective (Subtype.ext h))
  let L (j : Fin (N+1)) : MvPolynomial ι K :=
    (Lagrange.basis Finset.univ a j).eval₂ MvPolynomial.C (MvPolynomial.X i)
  refine ⟨a, L, ?_, ?_⟩
  · intro j
    rw [← hq]
    exact (E j.val).property
  · intro p hp x
    have hd : p.degree < (↑(Finset.univ : Finset (Fin (N+1))).card : WithBot ℕ) := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [Finset.card_univ, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
    have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by
      ext y
      simp
    have hL (j) : MvPolynomial.eval x (L j) = (Lagrange.basis Finset.univ a j).eval (x i) := by
      unfold L
      rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X]
      rfl
    have hi := congrArg (Polynomial.eval (x i)) (Lagrange.eq_interpolate ha.injOn hd)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hi
    refine hi.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hL, mul_comm]

end OpenInterpolation
end

section
namespace OpenInterpolation

open MvPolynomial
variable {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]

noncomputable def pin (i : ι) (a : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (Function.update X i (C a))

omit [CharZero K] in
theorem pin_eval (x : ι → K) (i : ι) (a : K) (p : MvPolynomial ι K) :
    eval x (pin i a p) = eval (Function.update x i a) p := by
  have h : (aeval x).comp (pin i a) = aeval (Function.update x i a) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [pin]
    · simp [pin,hj]
  exact DFunLike.congr_fun h p

omit [CharZero K] in
theorem patch (D : MvPolynomial ι K) (F : (ι → K) → K) (N : ℕ)
    (hs : ∀ b, eval b D ≠ 0 → ∀ i : ι,
      ∃ p : Polynomial K, p.natDegree ≤ N ∧ ∀ t : K, eval (Function.update b i t) D ≠ 0 →
        p.eval t = F (Function.update b i t))
    (gr : ∀ b : ι → K, eval b D ≠ 0 → ∀ i : ι,
      ∃ (a : Fin (N+1) → K) (L : Fin (N+1) → MvPolynomial ι K),
        (∀ j, eval (Function.update b i (a j)) D ≠ 0) ∧ ∀ (p : Polynomial K),
          p.natDegree ≤ N → ∀ x : ι → K, p.eval (x i) = ∑ j, eval x (L j) * p.eval (a j))
    (s : Finset ι) (b : ι → K) (hb : eval b D ≠ 0) :
    ∃ P Q : MvPolynomial ι K, eval b Q ≠ 0 ∧ ∀ x : ι → K,
      (∀ i ∉ s, x i = b i) → eval x Q ≠ 0 → eval x D ≠ 0 ∧ eval x P = F x := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨C (F b),1,by simp,?_⟩
    intro x hx _
    have he : x = b := funext fun i ↦ hx i (by simp)
    subst x
    exact ⟨hb,eval_C _⟩
  | @insert i s _ ih =>
    obtain ⟨a,L,ha,hL⟩ := gr b hb i
    choose P Q hQ hP using fun j ↦ ih _ (ha j)
    refine ⟨∑ j, L j * pin i (a j) (P j), D * ∏ j, pin i (a j) (Q j), ?_, ?_⟩
    · rw [map_mul,map_prod]
      exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by rw [pin_eval]; exact hQ j))
    intro x hx hxQ
    rw [map_mul,map_prod] at hxQ
    obtain ⟨hxD,hq⟩ := mul_ne_zero_iff.mp hxQ
    have hp (j : Fin (N+1)) := hP j (Function.update x i (a j)) (by
      intro u hu
      by_cases h : u = i
      · subst u; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hx u (by simp [h,hu])) (by
      rw [← pin_eval]
      exact Finset.prod_ne_zero_iff.mp hq j (Finset.mem_univ _))
    refine ⟨hxD,?_⟩
    obtain ⟨p,hdeg,hpe⟩ := hs x hxD i
    have he : p.eval (x i) = F x := by simpa using hpe (x i) (by simpa)
    rw [← he, hL p hdeg x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, pin_eval, (hp j).2, hpe _ (hp j).1]

omit [DecidableEq ι] in
theorem glue {F : (ι → K) → K} {D : MvPolynomial ι K}
    (b : ι → K) (hb : eval b D ≠ 0)
    (h : ∀ a, eval a D ≠ 0 → ∃ P Q : MvPolynomial ι K, eval a Q ≠ 0 ∧
      ∀ x, eval x Q ≠ 0 → eval x P = F x) :
    ∃ P : MvPolynomial ι K, ∀ x, eval x D ≠ 0 → eval x P = F x := by
  obtain ⟨P,Q,hQ,hP⟩ := h b hb
  refine ⟨P,?_⟩
  intro a ha
  obtain ⟨R,S,hS,hR⟩ := h a ha
  have he : (P-R) * (Q*S) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, map_sub, map_zero]
    by_cases hq : eval x Q = 0
    · rw [hq, zero_mul, mul_zero]
    by_cases hs : eval x S = 0
    · rw [hs,mul_zero,mul_zero]
    rw [hP x hq,hR x hs,sub_self,zero_mul]
  have hne : Q*S ≠ 0 := mul_ne_zero (fun e ↦ hQ (by rw [e,map_zero]))
    (fun e ↦ hS (by rw [e,map_zero]))
  rw [sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne), hR a hS]

end OpenInterpolation
end

end GoldbachCircleToolkit
