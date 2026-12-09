import Mathlib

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

## Attribution

`minFac_pow_cardFactors_le` and `cardFactors_lt_of_minFac_pow_lt` are adapted from the proof of
`Conjectures.Goldbach.RoughFifthBridge_aux.minFac_pow_cardFactors_le` /
`cardFactors_le_four` in `CGandGameEngineLearner/goldbach-proofs`
(`lean/Conjectures/Goldbach/RoughFifthBridge.lean`, Apache-2.0).  The fibre decomposition and the
damped-moment statements are new here.
-/

namespace GoldbachCircleToolkit.CardFactorsFibre

open Finset

/-- For `1 < n`, the smallest prime factor raised to the number of prime factors (with
multiplicity) is at most `n`. -/
theorem minFac_pow_cardFactors_le {n : ℕ} (hn : 1 < n) :
    n.minFac ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hmain : ∀ l : List ℕ, (∀ a ∈ l, n.minFac ≤ a) → n.minFac ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha : n.minFac ≤ a := h a (by simp)
      have hl : ∀ b ∈ l, n.minFac ≤ b := by
        intro b hb
        exact h b (by simp [hb])
      calc n.minFac ^ (a :: l).length = n.minFac * n.minFac ^ l.length := by
            simp [pow_succ, Nat.mul_comm]
        _ ≤ a * l.prod := Nat.mul_le_mul ha (ih hl)
        _ = (a :: l).prod := by simp
  calc n.minFac ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod := by
        apply hmain
        intro a ha
        exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
          (Nat.dvd_of_mem_primeFactorsList ha)
    _ = n := Nat.prod_primeFactorsList (by omega)

/-- If `n` is below the `K`-th power of its smallest prime factor, then `Ω n < K`. -/
theorem cardFactors_lt_of_minFac_pow_lt {n K : ℕ} (hn : 1 < n)
    (h : n < n.minFac ^ K) : ArithmeticFunction.cardFactors n < K := by
  have hmin : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hpow : n.minFac ^ ArithmeticFunction.cardFactors n < n.minFac ^ K :=
    (minFac_pow_cardFactors_le hn).trans_lt h
  exact (Nat.pow_lt_pow_iff_right hmin).mp hpow

/-- Fibre decomposition: a sum of `f ∘ Ω` over `s` is the sum over the finitely many fibre
counts, provided `Ω` is bounded by `K` on `s`. -/
theorem sum_fibre_cardFactors {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (K : ℕ)
    (hK : ∀ n ∈ s, ArithmeticFunction.cardFactors n ≤ K) (f : ℕ → M) :
    ∑ n ∈ s, f (ArithmeticFunction.cardFactors n)
      = ∑ k ∈ Finset.range (K + 1),
          (s.filter (fun n => ArithmeticFunction.cardFactors n = k)).card • f k := by
  classical
  have hcover : s = (Finset.range (K + 1)).biUnion
      (fun k => s.filter (fun n => ArithmeticFunction.cardFactors n = k)) := by
    ext n
    constructor
    · intro hn
      refine Finset.mem_biUnion.mpr ⟨ArithmeticFunction.cardFactors n, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n hn))
      · exact Finset.mem_filter.mpr ⟨hn, rfl⟩
    · intro hn
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hn
      exact (Finset.mem_filter.mp hk).1
  have hdisj : ((Finset.range (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => s.filter (fun n => ArithmeticFunction.cardFactors n = k)) := by
    intro k _ l _ hkl
    show Disjoint (s.filter (fun n => ArithmeticFunction.cardFactors n = k))
      (s.filter (fun n => ArithmeticFunction.cardFactors n = l))
    rw [Finset.disjoint_left]
    intro n hn hn'
    exact hkl ((Finset.mem_filter.mp hn).2.symm.trans (Finset.mem_filter.mp hn').2)
  conv_lhs => rw [hcover]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have : ∑ n ∈ s.filter (fun n => ArithmeticFunction.cardFactors n = k),
      f (ArithmeticFunction.cardFactors n)
      = ∑ _n ∈ s.filter (fun n => ArithmeticFunction.cardFactors n = k), f k := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [(Finset.mem_filter.mp hn).2]
  rw [this, Finset.sum_const]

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
