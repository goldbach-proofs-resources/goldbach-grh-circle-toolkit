import GoldbachCircleToolkit.DesignRectangleKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-! Worked instances for `GoldbachCircleToolkit.DesignRectangleKit`: one concrete finite
configuration for each of the six public theorems. -/

/-- `n = 3`, the triangle `Y = {{0,1}, {0,2}, {1,2}}` (each point in `d = 2` blocks, each pair
in `l = 1` block) and `A = {0,1}`: the blocks meet `A` in `2`, `1`, `1` points, so the left
side is `4 + 1 + 1 = 6`, matching `d·#A + l·#A·(#A - 1) = 2·2 + 1·2·1 = 6`. -/
theorem designRectangleKitSecondMomentDemo :
    Finset.sum ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3)))
      (fun B => (({0, 1} : Finset (Fin 3)) ∩ B).card ^ 2) = 6 := by
  have hdeg : ∀ i : Fin 3,
      (({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))).filter
        (fun B => i ∈ B)).card = 2 := by
    decide
  have hpair : ∀ i j : Fin 3, i ≠ j →
      (({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))).filter
        (fun B => i ∈ B ∧ j ∈ B)).card = 1 := by
    decide
  rw [DesignRectangle.design_second_moment 3 2 1
    ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3)))
    ({0, 1} : Finset (Fin 3)) hdeg hpair]
  decide

/-- `m = n = 2` with the `k = 2` rectangles `I = ({0}, {1})` and `J = ({0,1}, {0,1})`: they
cover the whole `2 × 2` grid, so `m·n = 4 ≤ 1·2 + 1·2 = 4` (the bound is sharp here). -/
theorem designRectangleKitCoverAreaDemo :
    (2 : ℕ) * 2 ≤ ∑ h : Fin 2,
      (if h = 0 then ({0} : Finset (Fin 2)) else {1}).card *
        ({0, 1} : Finset (Fin 2)).card := by
  refine DesignRectangle.cover_area_le_sum 2 2 2
    (fun h => if h = 0 then ({0} : Finset (Fin 2)) else {1})
    (fun _ => ({0, 1} : Finset (Fin 2))) ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- `n = 5`, `r = c = 1`, `s = 2`, so `F t = t·(5 - t)`: `F 2 = 6 = F 3` and
`(3 - 1)·3·F 3 = 2·3·6 = 36 = 3·2·6 = 3·(5 - 2 - 1)·F 2`. -/
theorem designRectangleKitSplitAreaRecurrenceDemo :
    (3 - 1) * (5 - 2) * (Nat.choose 3 1 * Nat.choose (5 - 3) 1) = 36 := by
  have h := DesignRectangle.split_area_recurrence 5 1 1 2 (by decide) (by decide) (by decide)
  dsimp only at h
  rw [h]
  decide

/-- `n = 5`, `r = c = 1`, `s = 2`: the monotonicity criterion reads
`F 2 ≤ F 3 ↔ 3·1 ≤ 1·3`, i.e. `6 ≤ 6 ↔ 3 ≤ 3`, which holds. -/
theorem designRectangleKitSplitAreaMonoDemo :
    Nat.choose 2 1 * Nat.choose (5 - 2) 1 ≤ Nat.choose 3 1 * Nat.choose (5 - 3) 1 := by
  have h := DesignRectangle.split_area_mono_iff 5 1 1 2 (by decide) (by decide) (by decide)
  dsimp only at h
  rw [h]

/-- `n = 4`, `r = c = 1` and the block `S = {0,1}`: the rows are `{0}, {1}` and the columns
are `{2}, {3}`, so the rectangle has area `2·2 = C(2,1)·C(2,1) = 4` and each row is disjoint
from each column. -/
theorem designRectangleKitSplitLayerFamilyDemo :
    (({0, 1} : Finset (Fin 4)).powersetCard 1).card *
        (((Finset.univ : Finset (Fin 4)) \ {0, 1}).powersetCard 1).card = 4 ∧
      ∀ A ∈ ({0, 1} : Finset (Fin 4)).powersetCard 1,
        ∀ B ∈ ((Finset.univ : Finset (Fin 4)) \ {0, 1}).powersetCard 1, Disjoint A B := by
  have h := DesignRectangle.split_layer_family 4 1 1 ({0, 1} : Finset (Fin 4))
  dsimp only at h
  refine ⟨?_, h.2⟩
  rw [h.1]
  decide

open scoped Fin.CommRing

/-- `k = 2` on `Fin (3·2 + 1) = Fin 7`, with the anchored window `I = {0,1}` and the constant
weight `w ≡ 1`, so `c = 2`: every rotation of `I` has weight `2`, and the theorem forces
`∑_{b ∈ B} 1 = 2` for every `2`-element subset `B` of `Fin 7`. -/
theorem designRectangleKitIntervalAnchorDemo :
    ∀ B ∈ ((Finset.univ : Finset (Fin 7)).powersetCard 2),
      Finset.sum B (fun _ => (1 : ℝ)) = 2 := by
  have h := DesignRectangle.interval_anchor_constant 2 (by decide)
  dsimp only at h
  intro B hB
  refine h (fun _ => (1 : ℝ)) 2 ?_ B hB
  intro B' hB'
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hB'
  have hinj : Function.Injective (fun i : Fin 7 => i + t) := by
    intro a b hab
    exact add_right_cancel hab
  have hcard : ((Finset.univ : Finset (Fin 7)).filter (fun i => i.val < 2)).card = 2 := by
    decide
  rw [Finset.sum_const, Finset.card_image_of_injective _ hinj, hcard]
  norm_num

end GoldbachCircleToolkitExamples
