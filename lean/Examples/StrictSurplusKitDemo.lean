import GoldbachCircleToolkit.StrictSurplusKit

/-!
# Applications of strict expansion

A column with insufficient reward can be removed. When all columns have
this property and cover the ground set, the canonical optimum is empty.
A final example bounds the total reward using overlap multiplicities.
-/

namespace GoldbachCircleToolkit.StrictSurplusDemo

open Finset StrictSurplus

open scoped Classical
variable {ι α : Type*} [DecidableEq α]
  {I : Finset ι} {T A : Finset α} {C : ι → Finset α}
  {c p : ι → ℝ} {w : α → ℝ} {i : ι}

/-- A single unaffordable set contains no selected elements. -/
theorem excluded (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (on : i ∈ I)
    (low : (∑ x ∈ T ∩ C i,w x) ≤ c i) : Disjoint A (C i) := by
  refine disjoint_left.mpr fun x hx inC => ?_
  have m := h.stable.single nn (touches.mpr ⟨on,x,hx,inC⟩)
  exact m.not_ge ((sum_le_sum_of_subset_of_nonneg
    (inter_subset_inter h.sub (Subset.refl _))
    (fun y hy _ => pw y (mem_inter.mp hy).1)).trans low)

theorem empty_optimum (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (cover : T ⊆ I.biUnion C)
    (low : ∀ i ∈ I,(∑ x ∈ T ∩ C i,w x) ≤ c i) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,hi,inC⟩ := mem_biUnion.mp (cover (h.sub hx))
  exact disjoint_left.mp (excluded h nn pw hi (low i hi)) hx inC

/-- A common lower bound on the number of covering sets saves the same
factor on the residual part of the sum. -/
theorem multiple_cover [DecidableEq ι] (h : Optimum I C c w T A)
    (nn : ∀ i ∈ I,0 ≤ c i) (d : ℝ) (large : 1 ≤ d)
    (many : ∀ x ∈ A,d ≤ ((touching I C A).filter fun i => x ∈ C i).card)
    (cap : ∀ i ∈ touching I C A,(∑ x ∈ A ∩ C i,w x) ≤ p i+c i) :
    (∑ x ∈ T,w x) ≤ (∑ i ∈ touching I C A,(1/d)*p i) + ∑ i ∈ touching I C T,c i := by
  have dp := zero_lt_one.trans_le large
  have co : Cover I C A (touching I C A) (fun _ => 1/d) := by
    refine ⟨Subset.refl _,fun _ _ => ⟨div_nonneg zero_le_one dp.le,(div_le_one dp).mpr large⟩,?_⟩
    intro x hx
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (one_le_div dp).mpr (many x hx)
  exact (h.estimate nn co cap).trans (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (co.billed_sub h.sub)
      fun i hi _ => nn i (touch_sub hi)))

end GoldbachCircleToolkit.StrictSurplusDemo
