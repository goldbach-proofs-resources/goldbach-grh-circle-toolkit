import GoldbachCircleToolkit.BalancedAllocationKit
import Mathlib.Data.Finset.Union

/-!
# Sharing a finite pool

Each participant can access some of the resources. Each resource
can contribute a total of at most one unit to all participants.
The joint capacities are given by cardinalities of unions.
-/

open Finset GoldbachCircleToolkit.BalancedAllocation

noncomputable section
namespace GoldbachCircleToolkit.BalancedAllocationDemo

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def capacity (A : ι → Finset α) (U : Finset ι) : ℝ := (U.biUnion A).card

theorem capacity_rank (S : Finset ι) (A : ι → Finset α) :
    Rank S (capacity A) := by
  refine ⟨by simp [capacity],?_,?_⟩
  · intro U V uv _
    exact Nat.cast_le.mpr (card_le_card (biUnion_subset_biUnion_of_subset_left A uv))
  intro U V _ _
  have sub : (U ∩ V).biUnion A ⊆ (U.biUnion A) ∩ (V.biUnion A) := by
    intro a ha
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp ha
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,mem⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,mem⟩⟩
  unfold capacity
  rw [union_biUnion]
  exact_mod_cast (Nat.add_le_add_left (card_le_card sub) _).trans_eq
    (card_union_add_card_inter (U.biUnion A) (V.biUnion A))

/-- Different participants can have different weights. -/
theorem shared_caps (S : Finset ι) (A : ι → Finset α) (w : ι → ℝ)
    (wp : ∀ i ∈ S,0 < w i) :
    ∃ x,feasible S (capacity A) x ∧ (∑ i ∈ S,x i) = capacity A S ∧
      ∀ y,feasible S (capacity A) y → ∀ a : ℝ,
        (∑ i ∈ S,min (y i) (a*w i)) ≤ ∑ i ∈ S,min (x i) (a*w i) := by
  obtain ⟨x,ok⟩ := balance (capacity_rank S A) wp
  exact ⟨x,ok.fits,ok.full,fun _ h a => ok.maximal h a⟩

/-- An exact distribution over tests on m distinct participants. -/
theorem subset_tests (S : Finset ι) (A : ι → Finset α) :
    ∃ x,feasible S (capacity A) x ∧ ∀ m ≤ S.card,
      ∃ F : Finset (Finset ι),F.Nonempty ∧
        (∀ U ∈ F,U ⊆ S ∧ U.card = m ∧
          ∀ V ⊆ S,m ≤ V.card → (∑ i ∈ U,x i) ≤ ∑ i ∈ V,x i) ∧
        (∀ y,feasible S (capacity A) y →
          (∑ U ∈ F,∑ i ∈ U,y i) ≤ ∑ U ∈ F,∑ i ∈ U,x i) := by
  obtain ⟨x,ok⟩ := balance (w:=fun _ => 1) (capacity_rank S A) (fun _ _ => zero_lt_one)
  exact ⟨x,ok.fits,fun _ hm => ok.fixed_card hm⟩

end GoldbachCircleToolkit.BalancedAllocationDemo
