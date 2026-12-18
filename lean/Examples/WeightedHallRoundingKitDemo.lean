import GoldbachCircleToolkit.WeightedHallRoundingKit

/-!
# Two consequences of weighted Hall rounding

With unit demands and unit items, one obtains disjoint nonempty
subsets. With heterogeneous tolerances, covering twice the requested
weights suffices to meet the original weights whenever every incident
item fits inside the weight requested by its destination.
-/

namespace GoldbachCircleToolkit.WeightedHallRoundingDemo

open Finset WeightedHallRounding
open scoped Classical

variable {α β : Type*} {U : Finset α} {I : Finset β} {f : α → Finset β}

theorem one_item_each (cover : ∀ J ⊆ I,J.card ≤ (touching U f J).card) :
    ∃ g : β → Finset α,(∀ i ∈ I,(g i).Nonempty ∧ g i ⊆ U ∧ (∀ z ∈ g i,i ∈ f z)) ∧
    ∀ i ∈ I,∀ j ∈ I,i ≠ j → Disjoint (g i) (g j) := by
  obtain ⟨g,h,d⟩ := unit_hall (U:=U) (I:=I) (f:=f) (n:=fun _ => 1)
    (fun J sub => by simpa using cover J sub)
  exact ⟨g,fun i hi => ⟨card_pos.mp (h i hi).2.2,(h i hi).1,(h i hi).2.1⟩,d⟩

theorem two_to_one {v : α → ℝ} {w : β → ℝ} (pos : ∀ i ∈ I,0 < w i)
    (small : Bounded U I f v w)
    (cover : ∀ J ⊆ I,2*(∑ j ∈ J,w j) ≤ ∑ z ∈ touching U f J,v z) :
    ∃ g : β → Finset α,
      (∀ i ∈ I,g i ⊆ U ∧ (∀ z ∈ g i,i ∈ f z) ∧ w i < ∑ z ∈ g i,v z) ∧
      ∀ i ∈ I,∀ j ∈ I,i ≠ j → Disjoint (g i) (g j) := by
  obtain ⟨g,h,d⟩ := weighted_hall (w:=fun j => 2*w j)
    (fun J js => by rw [←mul_sum];exact cover J js) pos small
  refine ⟨g,fun i hi => ⟨(h i hi).1,(h i hi).2.1,?_⟩,d⟩
  have bound := (h i hi).2.2
  dsimp only at bound
  linarith only [bound]

end GoldbachCircleToolkit.WeightedHallRoundingDemo
