/-
Copyright (c) 2026 Li Gonglin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Li Gonglin
-/
import GoldbachCircleToolkit.InvolutionPairingKit

namespace GoldbachCircleToolkit.InvolutionPairingDemo

open Finset InvolutionPairing

/-- A three-point weight with a two-element orbit and a fixed point. -/
def toyWeight (i : Fin 3) : ℕ := if i = 1 then 5 else 7

theorem endpoints_demo :
    pairedTerm Fin.rev Fin.val toyWeight 0 = 14 ∧
    pairedTerm Fin.rev Fin.val toyWeight 1 = 5 ∧
    pairedTerm Fin.rev Fin.val toyWeight 2 = 0 := by
  decide

/-- The fixed point is not doubled: the total is `14 + 5 + 0 = 19`. -/
theorem three_point_demo :
    (∑ i : Fin 3, pairedTerm Fin.rev Fin.val toyWeight i) = 19 := by
  rw [sum_pairedTerm Fin.rev Fin.rev_involutive Fin.val toyWeight]
  · decide
  · intro i
    fin_cases i <;> decide

/-- A non-injective rank keeps both members of the two-element orbit. -/
theorem tied_rank_demo :
    pairedTerm Fin.rev (fun _ : Fin 3 => 0) toyWeight 0 = 7 ∧
    pairedTerm Fin.rev (fun _ : Fin 3 => 0) toyWeight 2 = 7 := by
  decide

/-- Squaring a natural-valued function on any finite commutative group. -/
theorem convolution_square_demo {G : Type*} [CommGroup G] [Fintype G]
    (rank : G → ℕ) (f : G → ℕ) (c : G) :
    (∑ a : G, pairedTerm (fun b => b⁻¹ * c) rank
      (fun b => f b * f (b⁻¹ * c)) a) = ∑ a : G, f a * f (a⁻¹ * c) := by
  exact sum_group_pairedTerm rank (fun a b => f a * f b)
    (fun a b => Nat.mul_comm (f a) (f b)) c

end GoldbachCircleToolkit.InvolutionPairingDemo
