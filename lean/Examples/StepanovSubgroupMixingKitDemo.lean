import Mathlib
import GoldbachCircleToolkit.StepanovSubgroupMixingKit

open GoldbachCircleToolkit.OddModulusDoublingMixing
open GoldbachCircleToolkit.StepanovSubgroupMixing

/-- End-to-end worked example of `StepanovSubgroupMixingKit` on `p = 17` and the doubling-invariant
    subgroup `{1, 2, 4, 8, 16, 15, 13, 9} ⊆ ZMod 17`. -/
theorem stepanovSubgroupMixingKitDemo :
    let S : Finset (ZMod 17) := {1, 2, 4, 8, 16, 15, 13, 9}
    ((shiftArc (1 : ZMod 17) S).card : ℝ) ≤
      (S.card : ℝ) * ((S.card : ℝ) / (17 : ℝ) +
        (1 - (S.card : ℝ) / (17 : ℝ)) *
          (7 * (17 : ℝ) / (orderOf (2 : ZMod 17) : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) := by
  intro S
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hinv : doublingInvariant S := by
    intro x hx
    fin_cases hx <;> decide
  exact odd_prime_doubling_mixing_stepanov (p := 17) ⟨8, rfl⟩ hinv

/-- Worked example of the unconditional density-zero exceptional prime set bound at `X = 100`. -/
theorem stepanovSubgroupMixingKitDemoDensityZero :
    (((Finset.Icc 3 100).filter (fun p : ℕ =>
      p.Prime ∧ (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ ((9 : ℝ) / 20))).card : ℝ) ≤
      2 * (100 : ℝ) ^ ((9 : ℝ) / 10) :=
  small_order_primes_density_zero_bound (X := 100) (by decide)
