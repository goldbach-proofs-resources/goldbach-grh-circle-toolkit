import GoldbachCircleToolkit.NormalisedExpKit

/-!
# End-to-end demo for `NormalisedExpKit`

The kit is used the way the circle method uses it.

* A complete sum over one full period is `M`, since every term is `1`.
* A sum at the half-period `x = 1 / 2` is bounded by the kit's geometric estimate; the
  resonance hypothesis is discharged from `e (1 / 2) = -1`.
* The same sum at resonance `x = 0` equals `M`, which shows the hypothesis cannot be dropped.
* `eDiv` agrees with Mathlib's `ZMod.stdAddChar` on a concrete modulus, so a character sum
  indexed by `ZMod m` can be rewritten as a real phase sum; residues reduce, and the character
  of a product modulus factors by CRT pairing.
* The chord distance `‖e x - 1‖` is evaluated at the quarter and half periods, where the kit's
  formula is an equality, and the upper and lower bounds are applied at concrete points.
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

/-- The residue may be reduced first. -/
theorem normalisedExpDemo_modulus (h : ℕ) : eDiv 7 h (30 % 7) = eDiv 7 h 30 :=
  eDiv_modulus 7 h 30

/-- CRT pairing on `5` and `3`: the character of modulus `15` at the residue paired from `2`
and `4` factors into the characters of the two smaller moduli. -/
theorem normalisedExpDemo_pair (h : ℕ) :
    eDiv 15 h ((3 * 2 + 5 * 4) % 15) = eDiv 5 h 2 * eDiv 3 h 4 :=
  eDiv_pair 5 3 h 2 4

/-- `e` at the quarter period is `i`, at chord distance `√2` from `1`. -/
theorem normalisedExpDemo_quarter : ‖e (1 / 4 : ℝ) - 1‖ = Real.sqrt 2 := by
  rw [norm_e_sub_one, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
    abs_of_pos (by positivity)]
  ring

/-- Jordan's inequality is an equality at the half period: `‖e (1 / 2) - 1‖ = 2 = 4 * (1 / 2)`. -/
theorem normalisedExpDemo_half_chord : ‖e (1 / 2 : ℝ) - 1‖ = 2 := by
  rw [norm_e_sub_one, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- The Lipschitz bound at a concrete point. -/
theorem normalisedExpDemo_lipschitz : ‖e (1 / 100 : ℝ) - 1‖ ≤ Real.pi / 50 := by
  refine le_trans (norm_e_sub_one_le (1 / 100 : ℝ)) ?_
  rw [abs_of_pos (by norm_num), show (2 * Real.pi * (1 / 100 : ℝ) : ℝ) = Real.pi / 50 by ring]

/-- The lower bound over a whole period needs no case split on which half `x` is in: at
`x = 3 / 4` it reads `2 ≤ ‖e (3 / 4) - 1‖`, and `e (3 / 4) = -i` makes the distance `√2`. -/
theorem normalisedExpDemo_three_quarters :
    4 * min ((3 / 4 : ℝ)) (1 - (3 / 4 : ℝ)) ≤ ‖e (3 / 4 : ℝ) - 1‖ :=
  norm_e_sub_one_ge_period (by norm_num) (by norm_num)

/-- No hypothesis is needed in the nearest-integer form: `13 / 4` is `1 / 4` from `3`, so the
bound is `1 ≤ √2`. -/
theorem normalisedExpDemo_round : 4 * |(13 / 4 : ℝ) - 3| ≤ ‖e (13 / 4 : ℝ) - 1‖ := by
  have h := norm_e_sub_one_ge_round (13 / 4 : ℝ)
  norm_num at h ⊢
  exact h

/-- Away from both ends of the period: at `x = 1 / 4` the sine is at least `1 / 2`. -/
theorem normalisedExpDemo_sin_middle : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * (1 / 4 : ℝ)) := by
  have h := sin_pi_mul_lower_on_middle (δ := 1 / 4) (x := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- On `ZMod 5` the standard character at `2` is at least `8 / 5` from `1`. -/
theorem normalisedExpDemo_stdAddChar_lower :
    (8 : ℝ) ≤ 5 * ‖ZMod.stdAddChar (2 : ZMod 5) - 1‖ := by
  have h := stdAddChar_sub_one_lower 5 2 (by norm_num)
  norm_num at h ⊢
  exact h

end GoldbachCircleToolkit.NormalisedExpDemo
