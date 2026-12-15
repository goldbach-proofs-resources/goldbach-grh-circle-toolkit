import GoldbachCircleToolkit.SubgroupListProductKit

/-!
# Examples for `GoldbachCircleToolkit.SubgroupListProductKit`

The product of the trivial subgroup and the whole group `ZMod 6`: the order of each factor,
the cardinality of the product, the normalisation of the uniform measure on it, membership
of two lists, and one instance of the subgroup Cauchy-Schwarz step.
-/

open GoldbachCircleToolkit.SubgroupListProduct

namespace GoldbachCircleToolkit.SubgroupListProductDemo

open Finset
open scoped Classical

/-- The trivial subgroup of `ZMod 6` has order one. -/
theorem subgroupListProductDemo_card_bot : subgroupCard (⊥ : AddSubgroup (ZMod 6)) = 1 := by
  unfold subgroupCard
  rw [show (Finset.univ.filter (· ∈ (⊥ : AddSubgroup (ZMod 6)))) = {0} by ext x; simp]
  simp

/-- The whole group `ZMod 6` has order six. -/
theorem subgroupListProductDemo_card_top : subgroupCard (⊤ : AddSubgroup (ZMod 6)) = 6 := by
  unfold subgroupCard
  rw [show (Finset.univ.filter (· ∈ (⊤ : AddSubgroup (ZMod 6)))) = Finset.univ by ext x; simp]
  simp

/-- The product of the trivial subgroup and the whole group has six lists. -/
theorem subgroupListProductDemo_card_listProd :
    ((listProd [(⊥ : AddSubgroup (ZMod 6)), ⊤]).card : ℝ) = 6 := by
  rw [card_listProd]
  simp [subgroupListProductDemo_card_bot, subgroupListProductDemo_card_top]

/-- The uniform measure on that product has total mass one. -/
theorem subgroupListProductDemo_weight_mul_card :
    ([(⊥ : AddSubgroup (ZMod 6)), ⊤].map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ((listProd [(⊥ : AddSubgroup (ZMod 6)), ⊤]).card : ℝ) = 1 :=
  listProd_weight_mul_card _

/-- The list `[0, 3]` lies in the product of the trivial subgroup and the whole group. -/
theorem subgroupListProductDemo_mem : [0, 3] ∈ listProd [(⊥ : AddSubgroup (ZMod 6)), ⊤] := by
  refine mem_listProd_of_mem (by simp) ?_
  intro i hi
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- The list `[3, 0]` does not, since its first entry is not trivial. -/
theorem subgroupListProductDemo_not_mem :
    ¬ [3, 0] ∈ listProd [(⊥ : AddSubgroup (ZMod 6)), ⊤] := by
  intro h
  have h0 := mem_listProd_getElem h 0 (by simp)
  simp at h0
  exact absurd h0 (by decide)

/-- One step of the subgroup Cauchy-Schwarz inequality over `ZMod 6` along the trivial
subgroup, with the constant weight one: the left side is the square of the mean of `f` and the
right side averages the means of the multiplicative shifts. -/
theorem subgroupListProductDemo_cs_step (f : ZMod 6 → ℝ) :
    |(∑ x : ZMod 6, f x) / (6 : ℝ)| ^ 2 ≤
      (1 / (subgroupCard (⊥ : AddSubgroup (ZMod 6)) : ℝ)) *
        ∑ δ ∈ Finset.univ.filter (· ∈ (⊥ : AddSubgroup (ZMod 6))),
          |(∑ x : ZMod 6, deltaOneR δ f x) / (6 : ℝ)| := by
  simpa using weightedSubgroupCS_step ⊥ (fun _ => 1) f (fun _ => by simp) (fun _ _ _ => rfl)

end GoldbachCircleToolkit.SubgroupListProductDemo
