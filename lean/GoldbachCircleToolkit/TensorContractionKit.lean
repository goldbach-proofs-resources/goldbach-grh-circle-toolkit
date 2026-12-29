/-
Recover the span of a finite module-valued array from products of slotwise tests.
Main results include TensorContraction.contract, TensorContraction.expand_slot, TensorContraction.contract_delta, TensorContraction.span_eq.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Slotwise compression of finite arrays

A contraction tests an array with a product of one-variable functions.
A uniform compression in each slot suffices to recover the span of all
entries from contractions against products of the compressed tests.
The coefficient semiring can have zero divisors.
-/

namespace GoldbachCircleToolkit.TensorContraction

variable {R ι Z J M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Fintype ι] [DecidableEq ι] [Fintype Z] [Fintype J]

/-- Contract an array of module elements against a product of tests. -/
def contract (v : (ι → Z) → M) (H : ι → Z → R) : M :=
  ∑ y : ι → Z, (∏ i, H i (y i)) • v y

/-- A relation for one slot passes through the sums over all other slots.
The same coefficients must work for every choice of those other slots. -/
theorem expand_slot (v : (ι → Z) → M) (H : ι → Z → R) (a : ι)
    (b : J → Z → R) (c : J → R)
    (hs : ∀ y : ι → Z, (∑ z, H a z • v (Function.update y a z)) =
      ∑ j, c j • (∑ z, b j z • v (Function.update y a z))) :
    contract v H = ∑ j, c j • contract v (Function.update H a (b j)) := by
  classical
  cases isEmpty_or_nonempty Z with
  | inl hz =>
    have : IsEmpty (ι → Z) := ⟨fun f => hz.false (f a)⟩
    simp [contract]
  | inr hn =>
    let e := Equiv.funSplitAt a Z
    let Y := {i : ι // i ≠ a} → Z
    let base (y : Y) : ι → Z := e.symm (hn.some,y)
    have he (z : Z) (y : Y) : e.symm (z,y) = Function.update (base y) a z := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Prod.ext
      · change z = Function.update (base y) a z a
        rw [Function.update_self]
      funext j
      change y j = Function.update (base y) a z j
      rw [Function.update_of_ne j.property]
      exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (hn.some,y))) j).symm
    let weight (y : Y) := ∏ i ∈ Finset.univ.erase a, H i (base y i)
    have split (G : ι → Z → R) (hg : ∀ i, i ≠ a → G i = H i) :
        contract v G = ∑ y : Y, weight y • ∑ z, G a z • v (Function.update (base y) a z) := by
      rw [contract,← e.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [he,← Finset.prod_erase_mul _ _ (Finset.mem_univ a),Function.update_self,smul_smul]
      have ht : (∏ i ∈ Finset.univ.erase a, G i (Function.update (base y) a z i)) = weight y := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have h := (Finset.mem_erase.mp hi).1
        rw [hg i h,Function.update_of_ne h]
      rw [ht]
    have updated (j) := split (Function.update H a (b j)) (fun _ h => Function.update_of_ne h _ _)
    rw [split H (fun _ _ => rfl)]
    simp_rw [updated,Function.update_self,Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.smul_sum,hs (base y),Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
    simp only [Finset.smul_sum]

/-- Coordinate tests pick out one entry, including for the empty product. -/
theorem contract_delta [DecidableEq Z] (v : (ι → Z) → M) (y : ι → Z) :
    contract v (fun i z => if z = y i then (1 : R) else 0) = v y := by
  rw [contract,Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
  · simp
  intro z _ hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),zero_smul]

/-- Each slot can have its own family of compressed tests. No basis or
independence hypothesis is needed. -/
theorem span_eq (v : (ι → Z) → M) (b : ι → J → Z → R)
    (hs : ∀ (a : ι) (f : Z → R), ∃ c : J → R, ∀ y : ι → Z,
      (∑ z, f z • v (Function.update y a z)) =
        ∑ j, c j • (∑ z, b a j z • v (Function.update y a z))) :
    Submodule.span R (Set.range v) =
      Submodule.span R (Set.range (fun x : ι → J => contract v (fun i => b i (x i)))) := by
  classical
  let S := Submodule.span R (Set.range (fun x : ι → J => contract v (fun i => b i (x i))))
  have hall (t : Finset ι) (H : ι → Z → R) (h : ∀ i ∉ t, ∃ j, H i = b i j) :
      contract v H ∈ S := by
    induction t using Finset.induction_on generalizing H with
    | empty =>
      choose x hx using (fun i => h i (Finset.notMem_empty _))
      exact Submodule.subset_span ⟨x,congrArg (contract v) (funext hx).symm⟩
    | insert a t ha ih =>
      obtain ⟨c,hc⟩ := hs a (H a)
      rw [expand_slot v H a (b a) c hc]
      refine S.sum_mem fun j _ => S.smul_mem _ (ih _ ?_)
      intro i hi
      by_cases he : i = a
      · subst i
        exact ⟨j,Function.update_self _ _ _⟩
      rw [Function.update_of_ne he]
      exact h i (by simp [hi,he])
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    rw [← contract_delta (R := R) v y]
    exact hall Finset.univ _ (fun i hi => (hi (Finset.mem_univ i)).elim)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self y))

end GoldbachCircleToolkit.TensorContraction
