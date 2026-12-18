import GoldbachCircleToolkit.WeightedTrimmingKit

/-!
# A bounded candidate list and a quadratic estimate

The first example sets the threshold from a budget. The second
uses only pre-deletion sizes to obtain a quadratic bound.
A third example bounds the fourth moment after removing the largest loads.
-/

namespace GoldbachCircleToolkit.WeightedTrimmingDemo

open Finset WeightedTrimming

variable {ι α : Type*} [DecidableEq α] {T I : Finset ι} {C : ι → Finset α}
    {w : ι → ℝ} {V : Finset α} {H Q M U : ℝ}

theorem list_budget (wn : ∀ i ∈ T,0 ≤ w i) (mass : ∑ i ∈ T,w i ≤ U)
    (up : 0 < U) (mp : 0 < M) (C : ι → Finset α) :
    ((heavy T C w (U/M)).card:ℝ) ≤ M := by
  apply le_of_mul_le_mul_right _ (div_pos up mp)
  rw [mul_div_cancel₀ _ mp.ne']
  exact (heavy_card wn C _).trans mass

theorem quadratic (wn : ∀ i ∈ T,0 ≤ w i) (sub : I ⊆ T)
    (qp : 0 < Q) (cap : (V.card:ℝ) ≤ Q) (hn : 0 ≤ H)
    (big : ∀ i ∈ I,2*Q ≤ ((C i).card:ℝ)) :
    let A := heavy T C w H
    (∑ i ∈ I,w i*((((C i \ (V ∩ A)) \ (C i \ V)).card:ℝ)/(C i \ V).card)^2) ≤
      2*Q*H := by
  intro A
  have sizes i (hi : i ∈ I) :
      Q ≤ ((C i \ V).card:ℝ) ∧ ((C i).card:ℝ) ≤ 2*(C i \ V).card := by
    have part : ((C i \ V).card:ℝ) + ((C i ∩ V).card:ℝ) = (C i).card := by
      exact_mod_cast card_sdiff_add_card_inter (C i) V
    have bound := (Nat.cast_le.mpr (card_le_card
      (inter_subset_right : C i ∩ V ⊆ V))).trans cap
    constructor <;> linarith only [part,bound,big i hi]
  have core := recover wn sub qp (by norm_num : (0:ℝ) ≤ 2) hn
    (fun i hi => (sizes i hi).1) (fun i hi => (sizes i hi).2) cap Subset.rfl 1
  rw [pow_one] at core
  apply le_of_mul_le_mul_left _ qp
  exact core.trans_eq (by norm_num;ring)

/-- Removing the q largest point loads controls the fourth moment on the rest. -/
theorem fourth_tail {G A : Finset α} {q : ℕ} (wn : ∀ i ∈ T,0 ≤ w i)
    (inc : A ⊆ G) (size : A.card = min q G.card)
    (order : ∀ i ∈ A,∀ j ∈ G \ A,load T C w j ≤ load T C w i) :
    256*(q:ℝ)^3*(∑ j ∈ G \ A,(load T C w j)^4) ≤ 27*(∑ i ∈ T,w i)^4 := by
  have a := ranked_tail (fun j (_ : j ∈ G) => load_nonneg wn C j)
    inc size order (Subset.refl _) 3
  norm_num at a
  exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun j _ => load_nonneg wn C j) (load_bound wn C G) 4) (by norm_num))

end GoldbachCircleToolkit.WeightedTrimmingDemo
