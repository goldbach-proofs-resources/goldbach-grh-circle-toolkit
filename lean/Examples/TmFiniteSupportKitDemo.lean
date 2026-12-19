import Mathlib

import GoldbachCircleToolkit.TmFiniteSupportKit

/-!
# End-to-end demo for `TmFiniteSupportKit`

The demo machine has two states.  In state `0` it writes `true`, moves right and
enters state `1`; state `1` has no rows and halts the machine.

The two theorems below replay one and two transitions of this machine through
the finite-support dynamics `runS`, which keeps the state space finite so the
computation is decidable, and transport the result back to the tape-level
`run` with `run_cfg`.
-/

namespace GoldbachCircleToolkit

namespace TMFiniteSupport

/-- Demo machine: state `0` writes `true`, moves right into state `1`; state `1` halts. -/
def demoMachine : Machine 2 := fun s =>
  if s = 0 then (some (true, true, (1 : Fin 2)), none) else (none, none)

/-- One transition of the demo machine, computed through the finite dynamics. -/
theorem TmFiniteSupportKitDemo :
    run demoMachine (cfg 2 0 ∅) 1 = some (cfg 2 1 {-1}) := by
  rw [run_cfg]
  have h : runS 2 demoMachine 0 (∅ : Finset ℤ) 1 = some ((1 : Fin 2), {-1}) := by
    decide
  rw [h]
  rfl

/-- A second transition reaches the halting configuration. -/
theorem TmFiniteSupportKitDemoHalt :
    run demoMachine (cfg 2 0 ∅) 2 = none := by
  rw [run_cfg]
  have h : runS 2 demoMachine 0 (∅ : Finset ℤ) 2 = none := by
    decide
  rw [h]
  rfl

end TMFiniteSupport

end GoldbachCircleToolkit
