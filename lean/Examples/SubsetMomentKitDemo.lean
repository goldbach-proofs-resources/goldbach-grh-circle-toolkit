import GoldbachCircleToolkit.SubsetMomentKit

/-!
# Fixed-size sampling examples

The first example uses singleton supports to bound the second moment of
the size of an intersection. The second chooses one permutation for a family
of windows by combining the moment tail with the sum of exceptional ratios.
-/

open Finset
open GoldbachCircleToolkit.SubsetMoment
open scoped Classical

namespace GoldbachCircleToolkit.SubsetMomentDemo

variable {α ι J : Type*} [DecidableEq α] {B E : Finset α} {s k d : ℕ} {p C Y : ℝ}

theorem intersectionDemo (sub : E ⊆ B) (le : s ≤ B.card) (pp : 0 ≤ p)
    (prob : (s:ℝ) ≤ p*B.card) :
    (∑ A ∈ powersetCard s B,((E ∩ A).card:ℝ)^2) ≤
      (B.card.choose s:ℝ)*(2+E.card*p)^2 := by
  let f : α → Finset α := fun x => {x}
  have eq (A : Finset α) : E ∩ A = hits E f A := by ext x;simp [f,hits]
  simp_rw [eq]
  apply moment le pp prob (f:=f) (d:=1)
    (fun x hx => singleton_subset_iff.mpr (sub hx)) (fun x _ => by simp [f])
  intro W _ small
  have each (x) (_ : x ∈ E) :
      p^(f x \ W).card ≤ (if x ∈ W then (1:ℝ) else 0) + p := by
    by_cases hx : x ∈ W
    · rw [ite_eq_left hx,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hx)]
      simp [pp]
    rw [ite_eq_right hx,sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hx)]
    simp
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ le_rfl
  exact_mod_cast (card_le_card (show E.filter (· ∈ W) ⊆ W from fun _ h =>
    (mem_filter.mp h).2)).trans (show W.card ≤ 2 by omega)

theorem windowsDemo {L : Finset ι} {f : ι → Finset α} {I : Finset J} {w : J → Finset α}
    (inside : ∀ i ∈ L,f i ⊆ B) (arity : ∀ i ∈ L,(f i).card ≤ d)
    (pp : 0 ≤ p) (cost : ∀ W ⊆ B,W.card ≤ d*k → charge L f p W ≤ C)
    (on : ∀ j ∈ I,w j ⊆ B) (prob : ∀ j ∈ I,((w j).card:ℝ) ≤ p*B.card)
    (yp : 0 < Y) (total : (I.card:ℝ)*C^k < Y^k) :
    ∃ e : Equiv.Perm B,∀ j ∈ I,((hits L f (Shuffle.move e (w j))).card:ℝ) ≤ Y := by
  let F j := (powersetCard (w j).card B).filter fun A => Y < (hits L f A).card
  have size (j) (hj : j ∈ I) :
      ((F j).card:ℝ) ≤ C^k/Y^k*(B.card.choose (w j).card:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos yp _),mul_comm (C^k)]
    exact tail (card_le_card (on j hj)) pp (prob j hj) inside arity cost yp.le
  have small : (∑ _ ∈ I,C^k/Y^k) < 1 := by
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_lt_iff₀ (pow_pos yp _),one_mul]
    exact total
  obtain ⟨e,ok⟩ := Shuffle.simultaneously on (F:=F) (p:=fun _ => C^k/Y^k)
    (fun _ _ => filter_subset ..) size small
  refine ⟨e,fun j hj => le_of_not_gt fun h => ok j hj (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨Shuffle.move_sub e (on j hj),Shuffle.move_card ..⟩,h⟩)⟩

end GoldbachCircleToolkit.SubsetMomentDemo
