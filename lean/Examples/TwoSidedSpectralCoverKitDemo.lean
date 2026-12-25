/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TwoSidedSpectralCoverKit

/-! Two tables with large entries on opposite arms of a cross. -/

namespace GoldbachCircleToolkit.TwoSidedSpectralCover

/-- Both tables retain a unit entry at the bottom right. Their peaks are disjoint. -/
def crossEnergy (k i j : Bool) : ℝ :=
  if i && j then 1 else if k then (if i then 32 else 0) else (if j then 100 else 0)

/-- Neither table meets its bound before deletion. A single row and a single column
suffice for both, with different residual guarantees obtained from the soft weights. -/
theorem crossDemo :
    ∃ (R C : Finset Bool), R.card ≤ 1 ∧ C.card ≤ 1 ∧
      ∀ k : Bool, (∑ i with i ∉ R, ∑ j with j ∉ C, crossEnergy k i j) ≤
        if k then 18 else 6 := by
  let w : Bool → ℝ := fun i => if i then 1 else 0
  let v : Bool → ℝ := fun j => if j then 1 else 1 / 16
  let E : Bool → ℝ := fun k => if k then 3 else 1
  have H := roundCover w v crossEnergy (z := 1) (r := 1 / 3) (t := 1 / 2)
    (A := 1) (B := 15 / 16) (E := E) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by intro i; cases i <;> constructor <;> norm_num [w])
    (by intro j; cases j <;> constructor <;> norm_num [v])
    (by intro k i j; cases k <;> cases i <;> cases j <;> norm_num [crossEnergy])
    (by norm_num [Fintype.univ_bool, w])
    (by norm_num [Fintype.univ_bool, v])
    (by intro k; cases k <;> norm_num [Fintype.univ_bool, w, v, crossEnergy, E])
  obtain ⟨R, C, hR, hC, he⟩ := H
  refine ⟨R, C, ?_, ?_, ?_⟩
  · by_contra! h
    have h' : (2 : ℝ) ≤ R.card := by exact_mod_cast Nat.succ_le_of_lt h
    norm_num at hR
    linarith
  · by_contra! h
    have h' : (2 : ℝ) ≤ C.card := by exact_mod_cast Nat.succ_le_of_lt h
    norm_num at hC
    linarith
  · intro k
    refine (he k).trans ?_
    cases k <;> norm_num [E]

end GoldbachCircleToolkit.TwoSidedSpectralCover
