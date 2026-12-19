import GoldbachCircleToolkit.OddPerfectCapacityKit

/-!
End-to-end demo for `OddPerfectCapacityKit`: a concrete two-registration run at a single target
is legal and its length is bounded by the initial capacity potential, via the main theorem
`transition_count_le_capacity`.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectCapacity

open GoldbachCircleToolkit.OddPerfectCapacityKit

/-- Two unit registrations at the single target `0`, whose capacity is `2`, form a legal run
and hence their count is at most the initial potential `2`. -/
theorem oddPerfectCapacityDemo :
    ([(0, 1), (0, 1)] : List (Fin 1 × ℕ)).length ≤
      potential (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 0) := by
  have hvalid : validRun (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 0) [(0, 1), (0, 1)] := by
    simp [validRun, isValid, applyStep]
  exact transition_count_le_capacity _ _ (fun _ => by simp) _ hvalid

/-- The bound is attained: the initial potential of the single cap-`2` target is exactly `2`. -/
theorem oddPerfectCapacityPotentialDemo :
    potential (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 0) = 2 := by
  simp [potential]

end GoldbachCircleToolkitExamples.OddPerfectCapacity
