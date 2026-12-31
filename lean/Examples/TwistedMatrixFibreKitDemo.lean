/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.TwistedMatrixFibreKit
import Mathlib.FieldTheory.Perfect
import Mathlib.SetTheory.Cardinal.Finite

namespace GoldbachCircleToolkitExamples.TwistedMatrixFibreKit

open GoldbachCircleToolkit.TwistedMatrixFibre

/-- A nonlinear vector system over a finite perfect ring has as many solutions
as a single scalar equation. The offset can be any function of one linear form.
The scalar equation uses subtraction even when the characteristic is odd. -/
theorem scalar_root_countDemo {R I : Type*} [CommRing R] [Finite R] [Fintype I]
    (p : ℕ) [ExpChar R p] [PerfectRing R p] (a z : I → R) (f : R → I → R) :
    Nat.card {w : I → R // f (∑ i, a i * w i) + (fun i => w i ^ p) = z} =
      Nat.card {u : R // u ^ p = ∑ i, a i ^ p * (z i - f u i)} := by
  let A : Matrix Unit I R := fun _ i => a i
  let e := fibreEquiv (frobeniusEquiv R p) A (Equiv.refl (I → R))
    (fun u => f (u ())) z
  refine (Nat.card_congr e).trans (Nat.card_congr ?_)
  exact
    { toFun := fun u => ⟨u.val (), congrFun u.property ()⟩
      invFun := fun t => ⟨fun _ => t.val, funext fun _ => t.property⟩
      left_inv := fun u => Subtype.ext (funext fun j => by cases j; rfl)
      right_inv := fun _ => rfl }

end GoldbachCircleToolkitExamples.TwistedMatrixFibreKit
