/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CommonImageObstructionKit

/-! Repeating one coordinate space doubles the local restriction cost. -/

open Module Submodule GoldbachCircleToolkit.CommonImageObstruction

namespace GoldbachCircleToolkit.CommonImageObstructionDemo

/-- Two copies of the same evaluation block charge twice its restriction rank. -/
theorem repeated_coordinate {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (R : Submodule K U) (X : Submodule K (Dual K U)) :
    IsLeast (codimensions (block (fun _ : Bool => evaluateOn X)) R Set.univ)
      (2 * finrank K (X.map R.dualRestrict)) := by
  simpa [two_mul] using least_codim_restrictions R (fun _ : Bool => X) span_univ

end GoldbachCircleToolkit.CommonImageObstructionDemo
