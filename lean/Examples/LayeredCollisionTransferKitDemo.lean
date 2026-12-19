import GoldbachCircleToolkit.LayeredCollisionTransferKit

/-!
# Demo for `LayeredCollisionTransferKit`

A concrete closed instance: the two-element type `Fin 2` with a constant first
weight (`Unit`) and the parity-test second weight (`Bool`).  Every layer carries
exactly the two `Bool` values, so `Ssup = 2` is a valid layer bound.
-/

namespace GoldbachCircleToolkit.LayeredCollisionTransferDemo

open GoldbachCircleToolkit.LayeredCollisionTransfer

/-- The clean layer-reduction bound on a closed two-point instance. -/
theorem layered_collision_transfer_demo :
    ((Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        (fun _ : Fin 2 => ()) p.1 = (fun _ : Fin 2 => ()) p.2 ∧
        (fun x : Fin 2 => decide (x = 0)) p.1 ≠ (fun x : Fin 2 => decide (x = 0)) p.2)).card : ℝ)
      ≤ (2 - 1) * ∑ w ∈ (Finset.univ : Finset (Fin 2)).image (fun _ : Fin 2 => ()),
              ∑ s ∈ (Finset.univ : Finset (Fin 2)).image (fun x : Fin 2 => decide (x = 0)),
                ((Finset.univ.filter (fun x : Fin 2 =>
                    (fun _ : Fin 2 => ()) x = w ∧
                    (fun x : Fin 2 => decide (x = 0)) x = s)).card : ℝ) ^ 2 := by
  refine layer_reduction_clean (fun _ : Fin 2 => ()) (fun x : Fin 2 => decide (x = 0))
    2 (by norm_num) ?_
  intro w
  have hle := Finset.card_le_univ
    (Finset.univ.filter (fun s : Bool => ∃ x : Fin 2, (() : Unit) = w ∧ decide (x = 0) = s))
  have hc : Fintype.card Bool = 2 := by decide
  have h2 : (Finset.univ.filter (fun s : Bool =>
      ∃ x : Fin 2, (() : Unit) = w ∧ decide (x = 0) = s)).card ≤ 2 := by
    omega
  exact_mod_cast h2

end GoldbachCircleToolkit.LayeredCollisionTransferDemo