import GoldbachCircleToolkit.HallDeficiencyKit

/-!
# A family with one unavoidable omission

Contributed by lmhy006 under Apache-2.0.
-/

namespace GoldbachCircleToolkit.Examples

open Finset GoldbachCircleToolkit.HallDeficiency

/-- Two indices can use only false. A third can use only true.
The maximum neighborhood deficit is one, so an optimum has size two. -/
theorem hallDeficiencyDemo :
    ∃ T ⊆ range 3, HasReps (fun x : ℕ => ({decide (2 ≤ x)} : Finset Bool)) T ∧
      T.card = 2 := by
  let N (x : ℕ) : Finset Bool := {decide (2 ≤ x)}
  have hd : (range 3).powerset.sup (fun X => X.card - (X.biUnion N).card) = 1 := by
    unfold N
    decide
  obtain ⟨T,ht,hr,hc⟩ := optimal_selection (range 3) N
  rw [hd,card_range] at hc
  exact ⟨T,ht,hr,by omega⟩

end GoldbachCircleToolkit.Examples
