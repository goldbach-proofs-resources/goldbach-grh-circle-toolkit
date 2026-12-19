/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.PartialMealyBounds

namespace GoldbachCircleToolkitExamples.PartialMealyBounds

open GoldbachCircleToolkit.PartialMealyBounds

/-- A counter accepts two ticks (`false`) before a further tick halts.
The reset input (`true`) is unspecified at role 1. Role 3 describes a
second entry with one tick remaining and requires an acknowledged reset. -/
def counter : Spec (Fin 4) Bool Bool
  | 0, false => some (some (false, 1))
  | 1, false => some (some (false, 2))
  | 3, false => some (some (false, 2))
  | _, false => some none
  | 3, true => some (some (true, 0))
  | _, true => none

def stages (i : Fin 3) : Fin 4 := i.castSucc

/-- Only ticks are needed. The first tick gives the same output at stages 0 and 1,
but the second tick halts from stage 1 and produces an output from stage 0. -/
theorem minimum {S : Type} [Fintype S] {impl : S → Bool → Option (Bool × S)}
    {place : Fin 4 → S} (h : Realizes counter impl place) : 3 ≤ Fintype.card S := by
  have sep : Separated counter [false] 2 stages := by unfold Separated; decide
  simpa using card_le_of_separated h sep

/-- In a smallest implementation the second entry must denote stage 1. -/
theorem forced {impl : Fin 3 → Bool → Option (Bool × Fin 3)} {place : Fin 4 → Fin 3}
    (h : Realizes counter impl place) : place 3 = place 1 := by
  have sep : Separated counter [false] 2 stages := by unfold Separated; decide
  exact forced_at_bound h sep rfl (q := 3) (j := 1) (tests := [false]) (d := 2) (by decide)

/-- Supply a three-state realization, including the reset at the shared state. -/
theorem achieved : ∃ (impl : Fin 3 → Bool → Option (Bool × Fin 3)) (place : Fin 4 → Fin 3),
    Realizes counter impl place := by
  let impl : Fin 3 → Bool → Option (Bool × Fin 3)
    | 0, false => some (false, 1)
    | 1, false => some (false, 2)
    | _, false => none
    | _, true => some (true, 0)
  let place : Fin 4 → Fin 3
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | _ => 1
  refine ⟨impl, place, ?_⟩
  unfold Realizes impl place
  decide

end GoldbachCircleToolkitExamples.PartialMealyBounds
