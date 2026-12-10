import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.DIProposition3DyadicKit

/-!
# Absorbing the row-sum constant into `N^ε`

`DIProposition3DyadicKit.dyadic_row_sum_le` proves the DI row-sum intermediate
on the dyadic block with an explicit constant: for `1 ≤ c`,

`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂|
   ≤ 2 · c.divisors.card · (1 + log ⌊N⌋) · proposition3CoefficientEnergy N b`.

The intermediate recorded in the docstring of
`DIProposition3OscillatoryKit.diShiftedRowSum_le` is written with the constant
absorbed: `≪ N^ε ‖b_N‖₂²`.  That docstring names the shifted-block step as the
missing one; `DIProposition3AssemblyKit`, `DIProposition3TwoSidedKit` and
`DIProposition3DyadicKit` supply it.  This module supplies the remaining
absorption of the explicit constant into `C · N^ε`.

## What this file contains

`one_add_log_floor_le_rpow` bounds the logarithmic factor: for `1 ≤ N` and
`δ > 0`,

`1 + log ⌊N⌋ ≤ (1 + 1/δ) · N^δ`.

`dyadic_row_sum_le_rpow` is the absorbed form.  For `ε > 0` there is `C > 0`,
depending only on `ε`, such that for all `N ≥ 1`, `b`, `c ≥ 1` and `c ≤ N`,

`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂|
   ≤ C · N^ε · proposition3CoefficientEnergy N b`.

The divisor factor uses `ArithmeticDivisorConstantsKit.divisor_card_le_rpow` at
exponent `ε/2`, and the logarithmic factor uses `one_add_log_floor_le_rpow` at
the same exponent, so the two `N^{ε/2}` factors multiply to `N^ε`.

## What this file does not contain

Nothing here proves `proposition3Estimate127`.  The hypothesis `c ≤ N` is stated
explicitly rather than derived.  Upstream, both
`DIProposition3OscillatoryKit.proposition3Estimate127` and
`DIProposition3RangeKit.proposition3Estimate127UpperRange` carry the strict
inequality `(P.modulusC : ℝ) < N` on the modulus, and without such a bound
`c.divisors.card` cannot be bounded by a power of `N`.  The intermediate itself
is this repository's own step, not a printed line of the paper.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit

namespace DIProposition3RowSumEpsilon

/-- The logarithmic factor of the row-sum constant: for `1 ≤ N` and `δ > 0`,

`1 + log ⌊N⌋ ≤ (1 + 1/δ) · N^δ`. -/
theorem one_add_log_floor_le_rpow {N δ : ℝ} (hN : 1 ≤ N) (hδ : 0 < δ) :
    1 + Real.log ((Nat.floor N : ℕ) : ℝ) ≤ (1 + 1 / δ) * N ^ δ := by
  have hNpos : 0 < N := by linarith
  have hfloor : ((Nat.floor N : ℕ) : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hfloor_pos : (0 : ℝ) < ((Nat.floor N : ℕ) : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hN
  have hlog : Real.log ((Nat.floor N : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log hfloor_pos hfloor
  have hrpow_pos : 0 < N ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hlogrpow : δ * Real.log N ≤ N ^ δ := by
    have h1 : Real.log (N ^ δ) = δ * Real.log N := Real.log_rpow hNpos δ
    have h2 : Real.log (N ^ δ) ≤ N ^ δ - 1 := Real.log_le_sub_one_of_pos hrpow_pos
    linarith
  have hlogN : Real.log N ≤ N ^ δ / δ := by
    rw [le_div_iff₀ hδ]
    linarith [mul_comm (Real.log N) δ]
  have hone : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
  have hsum : 1 + N ^ δ / δ ≤ (1 + 1 / δ) * N ^ δ := by
    have heq : (1 + 1 / δ) * N ^ δ = N ^ δ + N ^ δ / δ := by ring
    linarith
  linarith

/-- The DI row-sum intermediate with the constant absorbed: for `ε > 0` there is
`C > 0`, depending only on `ε`, such that for all `N ≥ 1`, `b`, `c ≥ 1` with
`c ≤ N`,

`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂|
   ≤ C · N^ε · proposition3CoefficientEnergy N b`. -/
theorem dyadic_row_sum_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ), 1 ≤ N → ∀ (b : ℕ → ℂ) (c : ℕ), 1 ≤ c → (c : ℝ) ≤ N →
        ∑ m₁ ∈ DIHybridLargeSieve.dyadicIndices N,
            ∑ m₂ ∈ (DIHybridLargeSieve.dyadicIndices N).erase m₁,
              ‖b m₁‖ * ‖b m₂‖ *
                ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
                  (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
          C * N ^ ε * DIProposition3.proposition3CoefficientEnergy N b := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨C₁, hC₁pos, hC₁⟩ := divisor_card_le_rpow hε2
  refine ⟨2 * C₁ * (1 + 2 / ε), by positivity, ?_⟩
  intro N hN b c hc hcN
  have hNpos : 0 < N := by linarith
  have hτ : (c.divisors.card : ℝ) ≤ C₁ * (c : ℝ) ^ (ε / 2) := hC₁ c hc
  have hcN' : (c : ℝ) ^ (ε / 2) ≤ N ^ (ε / 2) :=
    Real.rpow_le_rpow (by positivity) hcN hε2.le
  have hlog : 1 + Real.log ((Nat.floor N : ℕ) : ℝ) ≤ (1 + 2 / ε) * N ^ (ε / 2) := by
    have h := one_add_log_floor_le_rpow hN hε2
    have hconv : 1 + 1 / (ε / 2) = 1 + 2 / ε := by
      rw [one_div_div]
    rwa [hconv] at h
  have hsq : N ^ (ε / 2) * N ^ (ε / 2) = N ^ ε := by
    rw [← Real.rpow_add hNpos]
    rw [show ε / 2 + ε / 2 = ε by ring]
  have hlog_nn : 0 ≤ 1 + Real.log ((Nat.floor N : ℕ) : ℝ) := by
    have h1 : 0 < Nat.floor N := Nat.floor_pos.mpr hN
    have h2 : (1 : ℝ) ≤ ((Nat.floor N : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  have hτ' : (c.divisors.card : ℝ) ≤ C₁ * N ^ (ε / 2) :=
    hτ.trans (mul_le_mul_of_nonneg_left hcN' hC₁pos.le)
  have hconst : (c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ)) ≤
      C₁ * (1 + 2 / ε) * N ^ ε := by
    have h1 : (c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ)) ≤
        (C₁ * N ^ (ε / 2)) * ((1 + 2 / ε) * N ^ (ε / 2)) :=
      mul_le_mul hτ' hlog hlog_nn (by positivity)
    have h2 : (C₁ * N ^ (ε / 2)) * ((1 + 2 / ε) * N ^ (ε / 2)) =
        C₁ * (1 + 2 / ε) * (N ^ (ε / 2) * N ^ (ε / 2)) := by ring
    rw [h2, hsq] at h1
    exact h1
  have hE : 0 ≤ DIProposition3.proposition3CoefficientEnergy N b := by
    rw [DIProposition3.proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun n _ => sq_nonneg _
  have h := DIProposition3Dyadic.dyadic_row_sum_le N b c hc
  have hconst' : 2 * ((c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ))) ≤
      2 * (C₁ * (1 + 2 / ε) * N ^ ε) := by linarith [hconst]
  have hmul : (2 * ((c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ)))) *
      DIProposition3.proposition3CoefficientEnergy N b ≤
      (2 * (C₁ * (1 + 2 / ε) * N ^ ε)) *
      DIProposition3.proposition3CoefficientEnergy N b :=
    mul_le_mul_of_nonneg_right hconst' hE
  have heq : (2 * (C₁ * (1 + 2 / ε) * N ^ ε)) *
      DIProposition3.proposition3CoefficientEnergy N b =
      (2 * C₁ * (1 + 2 / ε)) * N ^ ε *
      DIProposition3.proposition3CoefficientEnergy N b := by ring
  exact h.trans (hmul.trans_eq heq)

end DIProposition3RowSumEpsilon

end GoldbachCircleToolkit
