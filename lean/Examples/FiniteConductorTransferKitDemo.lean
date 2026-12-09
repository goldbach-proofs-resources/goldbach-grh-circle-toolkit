import GoldbachCircleToolkit.FiniteConductorTransferKit

namespace GoldbachCircleToolkit.Examples

open Finset FiniteConductorTransfer

/-- At level six, weights at two and three are lost, while the weight at five survives. -/
theorem finiteConductorTransferDemo (w : ℕ → ℂ) :
    ‖weightedSum (1 : DirichletCharacter ℂ 6) {2,3,5} w-
      weightedSum (1 : DirichletCharacter ℂ 6).primitiveCharacter {2,3,5} w‖ ≤ ‖w 2‖+‖w 3‖ := by
  have hs : lostUnits (1 : DirichletCharacter ℂ 6) {2,3,5} = {2,3} := by
    unfold lostUnits
    rw [DirichletCharacter.conductor_one]
    decide
  have h := norm_sub_primitive_le (1 : DirichletCharacter ℂ 6) {2,3,5} w
  rw [hs] at h
  simpa using h

end GoldbachCircleToolkit.Examples
