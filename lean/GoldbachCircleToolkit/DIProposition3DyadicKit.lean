import Mathlib
import GoldbachCircleToolkit.DIHybridLargeSieveKit
import GoldbachCircleToolkit.DIProposition3Kit
import GoldbachCircleToolkit.DIProposition3OscillatoryKit
import GoldbachCircleToolkit.DIProposition3TwoSidedKit

/-!
# The DI row-sum intermediate on the dyadic block

`DIProposition3OscillatoryKit.diShiftedRowSum_le` records, in its docstring, that
reaching that module's own intermediate

`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(m₁ − m₂, c) / |m₁ − m₂| ≪ N^ε ‖b_N‖₂²`

needs one further step which is not formalised there.  `DIProposition3AssemblyKit`
and `DIProposition3TwoSidedKit` supply the combinatorial part: the off-diagonal
double sum is twice the sum over increasing pairs, the increasing pairs are
reindexed by their difference, and the resulting shifted sum is bounded by the
energy of a single block.

This module puts those together on the dyadic index set
`DIHybridLargeSieve.dyadicIndices N = {n : N < n ≤ 2N}` and states the result with
`DIProposition3.proposition3CoefficientEnergy N b` on the right.

## What this file contains

`dyadicIndices_mem` extracts the defining inequalities from membership.

`dyadicIndices_sub_le_floor` shows that two elements of `dyadicIndices N`, taken
in increasing order, differ by at most `Nat.floor N`.  It is the only step that
consumes the defining inequalities of the index set; `dyadicIndices_mem` merely
extracts them.

`dyadic_row_sum_le` is the row-sum intermediate with an explicit constant: for
`1 ≤ c`,

`∑_{m₁} ∑_{m₂ ≠ m₁} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂|
   ≤ 2 · c.divisors.card · (1 + log ⌊N⌋) · proposition3CoefficientEnergy N b`.

The weight sum is bounded by upstream
`DIProposition3OscillatoryKit.gcd_harmonic_row_sum_le`, and the right-hand energy
is `proposition3CoefficientEnergy N b` by upstream
`DIProposition3.proposition3CoefficientEnergy_eq_sum`.  No constant is hidden, and
no hypothesis beyond `1 ≤ c` is added: when `dyadicIndices N` is empty both sides
vanish, and when it is not, `0 < N` follows from membership.

## What this file does not contain

Nothing here proves `proposition3Estimate127`.  The factor
`c.divisors.card · (1 + log ⌊N⌋)` is left explicit: absorbing it into `N^ε` needs
`ArithmeticDivisorConstantsKit.divisor_card_le_rpow` together with a bound for
`1 + log ⌊N⌋`, and that step is not taken here.  The intermediate itself is this
repository's own step, not a printed line of the paper.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit

namespace DIProposition3Dyadic

/-- Membership in the dyadic index set gives the defining inequalities. -/
theorem dyadicIndices_mem {N : ℝ} {n : ℕ} (hn : n ∈ DIHybridLargeSieve.dyadicIndices N) :
    N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
  unfold DIHybridLargeSieve.dyadicIndices at hn
  exact (Finset.mem_filter.mp hn).2

/-- Two elements of `dyadicIndices N`, taken in increasing order, differ by at
most `Nat.floor N`. -/
theorem dyadicIndices_sub_le_floor {N : ℝ} {x y : ℕ}
    (hx : x ∈ DIHybridLargeSieve.dyadicIndices N)
    (hy : y ∈ DIHybridLargeSieve.dyadicIndices N) (hxy : x < y) :
    y - x ≤ Nat.floor N := by
  have hx' := dyadicIndices_mem hx
  have hy' := dyadicIndices_mem hy
  have hle : ((y - x : ℕ) : ℝ) ≤ N := by
    rw [Nat.cast_sub (le_of_lt hxy)]
    linarith [hx'.1, hy'.2]
  exact (Nat.le_floor_iff (by linarith [hx'.1] : 0 ≤ N)).mpr hle

/-- The DI row-sum intermediate on the dyadic block, with an explicit constant:
for `1 ≤ c`,

`∑_{m₁ ∈ dyadicIndices N} ∑_{m₂ ∈ (dyadicIndices N).erase m₁}
     ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂|
   ≤ 2 · c.divisors.card · (1 + log ⌊N⌋) · proposition3CoefficientEnergy N b`. -/
theorem dyadic_row_sum_le (N : ℝ) (b : ℕ → ℂ) (c : ℕ) (hc : 1 ≤ c) :
    ∑ m₁ ∈ DIHybridLargeSieve.dyadicIndices N,
        ∑ m₂ ∈ (DIHybridLargeSieve.dyadicIndices N).erase m₁,
          ‖b m₁‖ * ‖b m₂‖ *
            ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
              (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
      2 * ((c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ))) *
        DIProposition3.proposition3CoefficientEnergy N b := by
  have hD : ∀ x ∈ DIHybridLargeSieve.dyadicIndices N,
      ∀ y ∈ DIHybridLargeSieve.dyadicIndices N, x < y → y - x ≤ Nat.floor N :=
    fun _ hx _ hy hxy => dyadicIndices_sub_le_floor hx hy hxy
  have hW : ∑ r ∈ Finset.Icc 1 (Nat.floor N), (Nat.gcd r c : ℝ) / (r : ℝ) ≤
      (c.divisors.card : ℝ) * (1 + Real.log ((Nat.floor N : ℕ) : ℝ)) :=
    DIProposition3Oscillatory.gcd_harmonic_row_sum_le hc
  have h := DIProposition3TwoSided.two_sided_gcd_row_sum_le
    (DIHybridLargeSieve.dyadicIndices N) b hD hW
  rw [← DIProposition3.proposition3CoefficientEnergy_eq_sum] at h
  exact h

end DIProposition3Dyadic

end GoldbachCircleToolkit
