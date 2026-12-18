import GoldbachCircleToolkit.BipartiteFourCycleKit

/-!
# Complete bipartite graphs

Take every ordered choice, including the degenerate ones. The local
coefficient can be taken to be the number m of edges, and the count is
m². On this family the right hand side of the cubic estimate is exactly
twice the left hand side. A universal constant below one is impossible.
-/

namespace GoldbachCircleToolkit.BipartiteFourCycleDemo

open Finset GoldbachCircleToolkit.BipartiteFourCycle
open scoped Classical

variable {α β : Type*}

/-- Apply the estimate on a complete graph with arbitrary finite sides. -/
theorem bipartiteFourCycleKitDemo (X : Finset α) (Y : Finset β) :
    let m := (X.card : ℝ) * Y.card
    let S := fun _ : α × α => Y ×ˢ Y
    let n := ∑ p ∈ X ×ˢ X, ((S p).card : ℝ)
    n = m ^ 2 ∧ n ^ 3 ≤ 2 * m * m ^ 3 * (Y.card : ℝ) ^ 2 * (X.card : ℝ) ^ 2 ∧
      2 * m * m ^ 3 * (Y.card : ℝ) ^ 2 * (X.card : ℝ) ^ 2 = 2 * n ^ 3 := by
  intro m S n
  let G := fun _ : β => X
  have e : (edgeCount Y G : ℝ) = m := by
    simp only [edgeCount, G, sum_const, smul_eq_mul, Nat.cast_mul, m, mul_comm]
  have select : IsSelection X Y G S := by
    intro p hp
    obtain ⟨a, b⟩ := mem_product.mp hp
    simp [S, commonRight, G, a, b]
  have pay : LocalBound X Y S m := by
    intro A a B b
    have sub := product_subset_product b b
    simp only [S, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    calc
      _ = ((A.card : ℝ) * B.card) * A.card * B.card := by ring
      _ ≤ _ := by
        unfold m
        have h : (A.card : ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card a)
        have k : (B.card : ℝ) ≤ Y.card := Nat.cast_le.mpr (card_le_card b)
        gcongr
  have size : n = m ^ 2 := by
    simp only [n, m, S, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    ring
  refine ⟨size, ?_, ?_⟩
  · rw [← e] at pay ⊢
    exact four_cycle_bound (fun _ _ => Subset.refl _) select pay
      (by positivity) (by positivity) (by positivity)
      (fun a ha => by simp [G, ha]) (fun _ _ => le_rfl)
  rw [size]
  unfold m
  ring

end GoldbachCircleToolkit.BipartiteFourCycleDemo
