import Mathlib
import GoldbachCircleToolkit.Red2SwitchingAndAnalyticToolsKit

/-!
# Fibre decomposition of sums over `Ω = ArithmeticFunction.cardFactors`

Sieve arguments constantly sum a function of the number of prime factors `Ω n` over a set `s`
of integers, and then replace that sum by a linear combination of the fibre counts
`#{n ∈ s | Ω n = k}`.  This module packages that step once, together with the two elementary
bounds that make the fibres finite:

* `minFac_pow_cardFactors_le`: `minFac n ^ Ω n ≤ n` for `1 < n`;
* `cardFactors_lt_of_minFac_pow_lt`: `n < minFac n ^ K` forces `Ω n < K`.

They give the exact fibre decomposition `sum_fibre_cardFactors` and its `Ω ∈ {1,2,3,4}` instance
`sum_pow_cardFactors`, the damped-moment expansion used for four-class sieves.

Scope note: these are elementary, unconditional identities.  Nothing here asserts any
distribution of primes, and no analytic estimate is formalised.

## Reuse

`minFac_pow_cardFactors_le` is the `1 < n` form of `Red2Tools.minFac_pow_cardFactors_le`
(`Red2SwitchingAndAnalyticToolsKit`, which needs only `0 < m`), so the toolkit keeps one proof
of this bound.  `sum_fibre_cardFactors` is Mathlib's `Finset.sum_fiberwise_of_maps_to'` with the
fibres indexed by `range (K + 1)`.

## Attribution

`minFac_pow_cardFactors_le` and `cardFactors_lt_of_minFac_pow_lt` were adapted from the proof of
`Conjectures.Goldbach.RoughFifthBridge_aux.minFac_pow_cardFactors_le` /
`cardFactors_le_four` in `CGandGameEngineLearner/goldbach-proofs`
(`lean/Conjectures/Goldbach/RoughFifthBridge.lean`, Apache-2.0).  The damped-moment statement
`sum_pow_cardFactors` is new here.
-/

namespace GoldbachCircleToolkit.CardFactorsFibre

open Finset

/-- For `1 < n`, the smallest prime factor raised to the number of prime factors (with
multiplicity) is at most `n`. -/
theorem minFac_pow_cardFactors_le {n : ℕ} (hn : 1 < n) :
    n.minFac ^ ArithmeticFunction.cardFactors n ≤ n :=
  Red2Tools.minFac_pow_cardFactors_le n (by omega)

/-- If `n` is below the `K`-th power of its smallest prime factor, then `Ω n < K`. -/
theorem cardFactors_lt_of_minFac_pow_lt {n K : ℕ} (hn : 1 < n)
    (h : n < n.minFac ^ K) : ArithmeticFunction.cardFactors n < K := by
  have hmin : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hpow : n.minFac ^ ArithmeticFunction.cardFactors n < n.minFac ^ K :=
    (minFac_pow_cardFactors_le hn).trans_lt h
  exact (Nat.pow_lt_pow_iff_right hmin).mp hpow

/-- Fibre decomposition: a sum of `f ∘ Ω` over `s` is the sum over the finitely many fibre
counts, provided `Ω` is bounded by `K` on `s`.  This is `Finset.sum_fiberwise_of_maps_to'`
with target `range (K + 1)`. -/
theorem sum_fibre_cardFactors {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (K : ℕ)
    (hK : ∀ n ∈ s, ArithmeticFunction.cardFactors n ≤ K) (f : ℕ → M) :
    ∑ n ∈ s, f (ArithmeticFunction.cardFactors n)
      = ∑ k ∈ Finset.range (K + 1),
          (s.filter (fun n => ArithmeticFunction.cardFactors n = k)).card • f k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.range (K + 1))
    (g := ArithmeticFunction.cardFactors)
    (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n hn))) f]
  simp only [Finset.sum_const]

/-- Damped four-class expansion: if `Ω` takes values in `{1,2,3,4}` on `s`, then the weighted
sum `∑ t ^ Ω n` is a linear combination of the four fibre counts. -/
theorem sum_pow_cardFactors {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 1 ≤ ArithmeticFunction.cardFactors n)
    (hK : ∀ n ∈ s, ArithmeticFunction.cardFactors n ≤ 4) (t : ℝ) :
    ∑ n ∈ s, t ^ ArithmeticFunction.cardFactors n
      = (s.filter (fun n => ArithmeticFunction.cardFactors n = 1)).card * t
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 2)).card * t ^ 2
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 3)).card * t ^ 3
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 4)).card * t ^ 4 := by
  classical
  have h0 : s.filter (fun n => ArithmeticFunction.cardFactors n = 0) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro n hn hzero
    have := hpos n hn
    omega
  have h := sum_fibre_cardFactors s 4 hK (fun k => t ^ k)
  simp only [Nat.reduceAdd] at h
  rw [h]
  simp only [h0, Finset.card_empty, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, nsmul_eq_mul]
  ring

end GoldbachCircleToolkit.CardFactorsFibre
