import GoldbachCircleToolkit.NormalisedExpKit

/-!
# End-to-end demo for `NormalisedExpKit`

The kit is used the way the circle method uses it.

* A complete sum over one full period is `M`, since every term is `1`.
* A sum at the half-period `x = 1 / 2` is bounded by the kit's geometric estimate; the
  resonance hypothesis is discharged from `e (1 / 2) = -1`.
* The same sum at resonance `x = 0` equals `M`, which shows the hypothesis cannot be dropped.
* `eDiv` agrees with Mathlib's `ZMod.stdAddChar` on a concrete modulus, so a character sum
  indexed by `ZMod m` can be rewritten as a real phase sum.
-/

namespace GoldbachCircleToolkit.NormalisedExpDemo

open NormalisedExp Finset

/-- `e` at the half period is `-1`. -/
theorem normalisedExpDemo_e_half : e (1 / 2 : ℝ) = -1 := by
  rw [e]
  have hpow : (2 * Real.pi * (1 / 2 : ℝ)) * Complex.I = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hpow]
  exact Complex.exp_pi_mul_I

/-- The complete sum over one full period is `M`: every term is `1`. -/
theorem normalisedExpDemo_complete (M : ℕ) :
    ∑ m ∈ Finset.range M, e (m : ℝ) = M := by
  simp only [e_nat, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- A sum at the half period is at most `min M 1`, which is strictly stronger than the
length bound `M` alone: the terms alternate. -/
theorem normalisedExpDemo_half (M : ℕ) :
    ‖∑ m ∈ Finset.range M, e ((1 / 2 : ℝ) * m)‖ ≤ min (M : ℝ) 1 := by
  have hne : e (1 / 2 : ℝ) ≠ 1 := by
    rw [normalisedExpDemo_e_half]
    norm_num
  have h := sum_e_le_min (1 / 2 : ℝ) M hne
  have hden : (2 / ‖1 - e (1 / 2 : ℝ)‖ : ℝ) = 1 := by
    rw [normalisedExpDemo_e_half]
    norm_num
  rw [hden] at h
  exact h

/-- At resonance the sum is `M`, so the hypothesis in `sum_e_le_min` is needed: the bound
`2 / ‖1 - e x‖` would have a vanishing denominator. -/
theorem normalisedExpDemo_resonance (M : ℕ) : ∑ m ∈ Finset.range M, e (0 * m) = M := by
  simp [e_zero]

/-- On a concrete modulus the bridge to `ZMod.stdAddChar` is an equality of two numbers. -/
theorem normalisedExpDemo_stdAddChar (h a : ℕ) :
    eDiv 7 h a = ZMod.stdAddChar ((h : ZMod 7) * (a : ZMod 7)) :=
  eDiv_eq_stdAddChar 7 h a

end GoldbachCircleToolkit.NormalisedExpDemo
