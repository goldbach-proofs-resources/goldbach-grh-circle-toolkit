/-
Demo of `GoldbachCircleToolkit.MajorArcSet` (kit `MajorArcSetKit`): the major arcs of level
`3` and half-width `1 / 100`, and the block arcs of level `3` at scale `100`.
-/
import GoldbachCircleToolkit.MajorArcSetKit

open MeasureTheory

namespace GoldbachCircleToolkit.MajorArcSetDemo

open GoldbachCircleToolkit.MajorArcSet

/-- The upstream statement, read at `Q = 3` and `δ = 1 / 100`: the arcs are measurable, lie in
`[0, 1]`, and have measure at most `3 * 10 * (2 / 100)`. -/
theorem majorArcSetUpstreamDemo :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 (3 : ℕ), ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 1 / 100}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤
        ENNReal.ofReal (((3 : ℕ) : ℝ) * (3 * ((3 : ℕ) : ℝ) + 1) * (2 * (1 / 100 : ℝ))) :=
  major_arc_measurable_and_vol 3 (1 / 100) (by norm_num)

/-- The numeric bound: the arcs of level `3` and half-width `1 / 100` have measure at
most `3 * 10 * 2 / 100 = 3 / 5`. -/
theorem majorArcSetDemo : volume (arcs 3 (1 / 100)) ≤ ENNReal.ofReal (3 / 5) := by
  have h := volume_arcs_le (Q := 3) (δ := 1 / 100) (by norm_num)
  rw [show ((3 : ℕ) : ℝ) * (3 * ((3 : ℕ) : ℝ) + 1) * (2 * (1 / 100 : ℝ)) = 3 / 5 by norm_num] at h
  exact h

/-- The arcs are measurable and lie in the unit interval. -/
theorem majorArcSetMeasurableDemo :
    MeasurableSet (arcs 3 (1 / 100)) ∧ arcs 3 (1 / 100) ⊆ Set.Icc (0 : ℝ) 1 :=
  ⟨measurableSet_arcs 3 (1 / 100), arcs_subset_Icc 3 (1 / 100)⟩

/-- `1 / 2` is the centre of the arc of denominator `2`, so it lies in the major arcs. -/
theorem halfMemArcsDemo : (1 / 2 : ℝ) ∈ arcs 3 (1 / 100) := by
  simp only [arcs, Set.mem_ofPred_eq]
  exact ⟨by norm_num, by norm_num, 2, by norm_num, 1, by norm_num, by decide, by norm_num⟩

/-- Both endpoints of the unit interval lie in the major arcs: `0 = 0 / 1` and `1 = 1 / 1`,
which is why the numerators range over `[-q, 2q]` rather than `[0, q]`. -/
theorem endpointsMemArcsDemo : (0 : ℝ) ∈ arcs 3 (1 / 100) ∧ (1 : ℝ) ∈ arcs 3 (1 / 100) := by
  constructor
  · simp only [arcs, Set.mem_ofPred_eq]
    exact ⟨le_rfl, by norm_num, 1, by norm_num, 0, by norm_num, by decide, by norm_num⟩
  · simp only [arcs, Set.mem_ofPred_eq]
    exact ⟨by norm_num, le_rfl, 1, by norm_num, 1, by norm_num, by decide, by norm_num⟩

/-- The block arcs of level `3` at scale `100` are measurable and have measure at most
`3 * 4 * (2 * 3 / 100) = 18 / 25`. -/
theorem blockArcsDemo :
    MeasurableSet (blockArcs 3 100) ∧ volume (blockArcs 3 100) ≤ ENNReal.ofReal (18 / 25) := by
  have h := volume_blockArcs_le_of_le 3 100
  rw [show ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1) * (2 * ((3 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) =
    18 / 25 by norm_num] at h
  exact ⟨measurableSet_blockArcs 3 100, h⟩

/-- The upstream measurability statement for the block arcs, read at `Q = 3`, `n = 100`. -/
theorem measurableBlockArcsDemo :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ 3 ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ ((3 : ℕ) : ℝ) / ((q : ℝ) * ((100 : ℕ) : ℝ))} :=
  measurable_block_arcs 3 100

/-- `1 / 2` lies in the block arcs: the radius `3 / 200` about `1 / 2` is one of them. -/
theorem halfMemBlockArcsDemo : (1 / 2 : ℝ) ∈ blockArcs 3 100 := by
  simp only [blockArcs, Set.mem_ofPred_eq]
  exact ⟨2, 1, by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩

end GoldbachCircleToolkit.MajorArcSetDemo
