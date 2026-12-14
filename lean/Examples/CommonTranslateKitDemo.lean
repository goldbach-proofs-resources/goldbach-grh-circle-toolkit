import GoldbachCircleToolkit.CommonTranslateKit

/-!
# Keeping half of a translate

The exceptional translates are chosen before the subsets W. Rounding
down the deletion budget to half of |W| loses a factor of at most 3
in the denominator when |W| is at least 2.
-/

open Finset
open GoldbachCircleToolkit.CommonTranslate
open scoped Pointwise Classical

namespace GoldbachCircleToolkit.CommonTranslateDemo

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem keepHalfDemo (D S : Finset G) (k : ℕ) :
    ∃ V ⊆ S,V.card ≤ k ∧ ∀ t ∈ S \ V,∀ W ⊆ offsets D t,2 ≤ W.card →
      ∃ C ⊆ W,W.card ≤ 2*C.card ∧
        ((C-C).card:ℝ)*(W.card:ℝ)^5*((k:ℝ)+1)^2 ≤ 288*(D.card:ℝ)^8 := by
  obtain ⟨V,inc,sz,go⟩ := simultaneous D S k
  refine ⟨V,inc,sz,?_⟩
  intro t ht W sub big
  let j := W.card / 2
  let C := adaptive D W j
  obtain ⟨on,small,cost⟩ := go t ht W sub j
  have half : W.card ≤ 2*C.card := by
    have eq : (W \ C).card = W.card-C.card := card_sdiff_of_subset on
    change (W \ C).card ≤ j at small
    unfold j at small
    omega
  have h : (W.card:ℝ) ≤ 3*(j:ℝ) := by
    exact_mod_cast (show W.card ≤ 3*j by unfold j;omega)
  refine ⟨C,on,half,?_⟩
  calc
    _ = ((C-C).card:ℝ)*(W.card:ℝ)^3*((k:ℝ)+1)^2*(W.card:ℝ)^2 := by ring
    _ ≤ ((C-C).card:ℝ)*(W.card:ℝ)^3*((k:ℝ)+1)^2*(3*(j:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    _ = 9*(((C-C).card:ℝ)*(W.card:ℝ)^3*(j:ℝ)^2*((k:ℝ)+1)^2) := by ring
    _ ≤ 9*(32*(D.card:ℝ)^8) := mul_le_mul_of_nonneg_left cost (by norm_num)
    _ = _ := by ring

end GoldbachCircleToolkit.CommonTranslateDemo
