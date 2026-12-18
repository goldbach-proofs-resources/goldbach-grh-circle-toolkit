/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CyclicDftMaskKit

/-!
# Examples for CyclicDftMaskKit

Concrete modulus-4 instantiations of `dft_mask_witness` and `exceptional_energy`.
-/

open Finset ZMod GoldbachCircleToolkit.CyclicDftMask
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.CyclicDftMaskDemo

/-- Frequency-masking any signal on `ZMod 4` onto `{0, 2}` with unit scaling `c = 1`
yields a witness whose `ℓ²` energy and pairing match the restricted spectral energy. -/
theorem maskWitnessMod4Demo (g : ZMod 4 → ℂ) :
    ∃ f : ZMod 4 → ℂ,
      (∀ k, dft f k = if k ∈ ({0, 2} : Finset (ZMod 4)) then dft g k else 0) ∧
      ((4 : ℝ) * ∑ x, ‖f x‖ ^ 2) = ∑ k ∈ ({0, 2} : Finset (ZMod 4)), ‖dft g k‖ ^ 2 ∧
      ((4 : ℂ) * ∑ x, f x * conj (g x)) =
        ↑(∑ k ∈ ({0, 2} : Finset (ZMod 4)), ‖dft g k‖ ^ 2) := by
  obtain ⟨f, h1, h2, h3⟩ := dft_mask_witness g ({0, 2} : Finset (ZMod 4)) (c := 1) zero_le_one
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k
    simpa using h1 k
  · simpa using h2
  · simpa using h3

/-- Exceptional-set energy bound on `ZMod 4` when `‖dft f k‖ ≤ 2` for every frequency `k`. -/
theorem exceptionalEnergyMod4Demo (f g : ZMod 4 → ℂ) (bad : Finset (ZMod 4))
    (hU : ∀ k, ‖dft f k‖ ≤ 2) (hbad : ∀ x ∈ bad, (1 : ℝ) ≤ ‖conv f g x‖) :
    (bad.card : ℝ) ≤ 4 * ∑ y, ‖g y‖ ^ 2 := by
  have h := exceptional_energy f g bad hU zero_le_one hbad
  simpa [show ((2 : ℝ) ^ 2) = 4 by norm_num] using h

end GoldbachCircleToolkit.CyclicDftMaskDemo
