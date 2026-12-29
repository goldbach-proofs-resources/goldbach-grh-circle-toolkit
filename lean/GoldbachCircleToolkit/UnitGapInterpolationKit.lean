/-
Interpolate arbitrary tables over a commutative ring exactly when all pairwise node differences are units.
Main results include UnitGapInterpolation.interpolate, UnitGapInterpolation.surjective_eval_iff, UnitGapInterpolation.eq_on_nodes_iff_dvd.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
/-
Interpolation with unit differences over a commutative ring.

surjective_eval_iff detects exactly when every table can be interpolated.
eq_on_nodes_iff_dvd describes every solution modulo a monic polynomial.
Original toolkit generalization of the contributors' finite interpolation
argument, supplemented with the converse and a kernel computation.
-/

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

namespace GoldbachCircleToolkit.UnitGapInterpolation
open Polynomial

variable {R ι : Type*} [CommRing R]

/-- Finite Lagrange interpolation works even with zero divisors, provided
every difference between distinct nodes is a unit. -/
theorem interpolate [Finite ι] (x y : ι → R) (h : Pairwise fun i j => IsUnit (x i - x j)) :
    ∃ p : R[X], ∀ i, p.eval (x i) = y i := by
  classical
  let _ := Fintype.ofFinite ι
  let L (i j : ι) := (X - C (x j)) * C (Ring.inverse (x i - x j))
  refine ⟨∑ i, C (y i) * ∏ j ∈ Finset.univ.erase i, L i j,?_⟩
  intro i
  rw [eval_finsetSum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [eval_mul,eval_C,eval_prod,Finset.prod_eq_one,mul_one]
    intro j hj
    simp only [L,eval_mul,eval_sub,eval_X,eval_C]
    exact Ring.mul_inverse_cancel _ (h (Finset.mem_erase.mp hj).1.symm)
  intro j _ hji
  rw [eval_mul,eval_prod,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩),
    mul_zero]
  simp [L]

/-- The unit condition is necessary, as is seen by interpolating a
function taking the values one and zero at a selected pair of nodes. -/
theorem surjective_eval_iff [Finite ι] (x : ι → R) :
    Function.Surjective (fun p : R[X] => fun i => p.eval (x i)) ↔
      Pairwise fun i j => IsUnit (x i - x j) := by
  classical
  constructor
  · intro hs i j hij
    obtain ⟨p,hp⟩ := hs (fun k => if i = k then 1 else 0)
    have he (k) : p.eval (x k) = if i = k then 1 else 0 := congrFun hp k
    apply isUnit_iff_dvd_one.mpr
    simpa [he,hij] using sub_dvd_eval_sub (x i) (x j) p
  intro h y
  obtain ⟨p,hp⟩ := interpolate x y h
  exact ⟨p,funext hp⟩

/-- The product of the node factors generates the kernel of evaluation. -/
theorem eq_on_nodes_iff_dvd [Fintype ι] (x : ι → R)
    (h : Pairwise fun i j => IsUnit (x i - x j)) (p q : R[X]) :
    (∀ i, p.eval (x i) = q.eval (x i)) ↔ (∏ i : ι, (X - C (x i))) ∣ p - q := by
  constructor
  · intro he
    apply Fintype.prod_dvd_of_coprime (s := fun i => X - C (x i))
      (fun {_ _} hij => isCoprime_X_sub_C_of_isUnit_sub (h hij))
    intro i
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,he,sub_self]
  intro hd i
  have hi : X - C (x i) ∣ p - q :=
    (Finset.dvd_prod_of_mem (fun i => X - C (x i)) (Finset.mem_univ i)).trans hd
  rwa [dvd_iff_isRoot,IsRoot.def,eval_sub,sub_eq_zero] at hi

end GoldbachCircleToolkit.UnitGapInterpolation
