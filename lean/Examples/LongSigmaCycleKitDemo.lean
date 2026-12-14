import Mathlib
import GoldbachCircleToolkit.LongSigmaCycleKit
import GoldbachCircleToolkit.SigmaCycleKit

/-!
End-to-end demo for `LongSigmaCycleKit`: the explicit 4/5/6-cycles of the `Φ₃`-sigma-graph,
the one-step rotation of a cycle, and the existence witness handed to the existence statements
of `GoldbachCircleToolkit.SigmaCycleKit`.

The kit reuses the graph vocabulary of `SigmaCycleKit` (`phi3`, `edge`, `rotate`, `isCycle`)
rather than redefining it, so every statement below mentions `SigmaCycleKit.isCycle` — the demo
is the intended entry point showing that the concrete cycle data and the abstract existence
results of `SigmaCycleKit` are two halves of the same picture.
-/

namespace GoldbachCircleToolkitExamples.LongSigmaCycle

open GoldbachCircleToolkit
open GoldbachCircleToolkit.LongSigmaCycleKit
open GoldbachCircleToolkit.SigmaCycleKit

/-- The mixed 4-cycle is a `Φ₃`-cycle. -/
theorem demo_fourCycle : SigmaCycleKit.isCycle [3, 13, 61, 97] :=
  fourCycle_3_13_61_97

/-- The unique pure 5-cycle below `10⁷` is a `Φ₃`-cycle. -/
theorem demo_fiveCycle :
    SigmaCycleKit.isCycle [151, 1093, 398581, 1621, 9631] :=
  fiveCycle_151_1093_398581_1621_9631

/-- Rotating the 4-cycle one step to the left keeps it a `Φ₃`-cycle. -/
theorem demo_rotate_isCycle :
    SigmaCycleKit.isCycle (SigmaCycleKit.rotate [3, 13, 61, 97]) :=
  rotate_mem_preserves fourCycle_3_13_61_97

/-- The rotated list, explicitly: `[3, 13, 61, 97] ↦ [13, 61, 97, 3]`. -/
theorem demo_rotate_value : SigmaCycleKit.rotate [3, 13, 61, 97] = [13, 61, 97, 3] := rfl

/-- An unconditional existence witness for the `isCycle` predicate. -/
theorem demo_exists : ∃ l : List ℕ, SigmaCycleKit.isCycle l :=
  ⟨[3, 13, 61, 97], fourCycle_3_13_61_97⟩

end GoldbachCircleToolkitExamples.LongSigmaCycle
