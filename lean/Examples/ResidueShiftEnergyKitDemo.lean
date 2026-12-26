/-
Copyright (c) 2026 PrussianBlueCN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.ResidueShiftEnergyKit

/-!
# Two signed shifts on an arbitrary integer window

For different residue classes only the diagonal remains. For equal classes
the two shifts share a single multiplier, even when the two offsets differ.
-/

open Finset GoldbachCircleToolkit.ResidueShift

namespace GoldbachCircleToolkitExamples.ResidueShift

noncomputable section

def difference (a b : ℤ) : Stencil (Fin 2) ℤ :=
  ⟨univ, ![a, b], ![1, -1]⟩

variable {q : ℕ} {a b : ℤ} (W : Finset ℤ) (D : ℤ → ℝ)

/-- Distinct classes eliminate both off-diagonal correlations. -/
theorem separated (h : (a : ZMod q) ≠ (b : ZMod q)) :
    energy (difference a b) W (Int.castAddHom (ZMod q)) D =
      2 * correlation W D 0 := by
  simp [energy, difference, Fin.sum_univ_two, h, h.symm]
  ring

/-- Two occurrences of the same shift with opposite signs cancel exactly. -/
theorem repeated (q : ℕ) (a : ℤ) :
    energy (difference a a) W (Int.castAddHom (ZMod q)) D = 0 := by
  simp [energy, difference, Fin.sum_univ_two]

/-- In a two-point window the first difference leaves just the two endpoints.
A circular correlation on the same two points would give zero. -/
theorem boundary_energy :
    energy (difference 0 1) ({0, 1} : Finset ℤ) (0 : ℤ →+ ℤ) (fun _ => 1) = 2 := by
  simp only [energy, difference, Fin.sum_univ_two, correlation,
    sum_pair (show (0 : ℤ) ≠ 1 by decide)]
  norm_num [restrictTo]

/-- With congruent shifts, the bound uses one class regardless of the modulus. -/
theorem sameClassDemo (h : (a : ZMod q) = (b : ZMod q))
    (J : ZMod q → ℝ) (f : ℤ → ℝ) (hJ : ∀ r, |J r| ≤ 1) (hf : ∀ x, |f x| ≤ 1) :
    (∑ p ∈ W, J p * D p * (f (p + a) - f (p + b))) ^ 2 ≤
      ((outputs (difference a b) W).card : ℝ) *
        energy (difference a b) W (Int.castAddHom (ZMod q)) D := by
  have hc : classes (difference a b) (Int.castAddHom (ZMod q)) = {(b : ZMod q)} := by
    ext r
    simp [classes, difference, Fin.exists_fin_two, h, eq_comm]
  have hp := pairing_sq_le_of_bounded (difference a b) W (Int.castAddHom (ZMod q))
    J D f hJ (fun x _ => hf x)
  rw [hc, card_singleton, Nat.cast_one, mul_one, one_pow, mul_one] at hp
  simpa [pairing, difference, Fin.sum_univ_two, sub_eq_add_neg] using hp

end

end GoldbachCircleToolkitExamples.ResidueShift
