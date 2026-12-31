/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.PairingContractionKit

/-!
# Reading two natural numbers from a rectangular array

The first matrix has a single constant row. The second has infinitely
many rows and two columns. Only the second probe suppresses the unwanted
term, since the first one responds equally to all labels.
-/

namespace GoldbachCircleToolkitExamples.PairingContractionKit

open GoldbachCircleToolkit.PairingContraction

/-- The pair of coefficients is unique even with a constant first matrix. -/
theorem rectangular_encodingDemo :
    let U : Matrix Unit ℕ ℕ := fun _ _ => 1
    let V : Matrix ℕ (Fin 2) ℕ := fun j m => j + m.val
    let f := fun i j l m => U i j * V l m
    let g := fun i j l m => U i l * V j m
    Function.Injective (fun c : ℕ × ℕ => c.1 • f + c.2 • g) := by
  intro U V f g
  let q : Fin 2 → ℕ := fun m => if m = 0 then 1 else 0
  obtain ⟨r, _, hr⟩ := retraction_of_local_pairings U V (fun _ => 1) q 0 1
    (by simp [U, V, q]) (by simp [U, V, q])
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  exact (hr x y).symm.trans ((congrArg r h).trans (hr u v))

end GoldbachCircleToolkitExamples.PairingContractionKit
